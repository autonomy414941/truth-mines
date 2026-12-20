/-
Copyright (c) 2026 Truth Mines Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Mathlib.NumberTheory.ModularForms.Discriminant
public import TruthMines.SquarefreeSmallConductorConverse.NewformTrace

/-!
# Converse Theorems Below `√N` for All Squarefree Levels `N`

This module assembles the headline theorems of `TruthMines.SquarefreeSmallConductorConverse`,
resolving the composite-level non-coprime denominator obstruction (`gcd(q, N) > 1`) in Weil's
`GL₂` converse theorem across **all squarefree levels `N ≥ 1`** and even weights `k = 2 m_k ≥ 2`:

1. **`squarefree_character_sum_converse` & `squarefree_atkinLehner_cuspForm_iff`**:
   Without assuming an Euler product, character-sum twist functional equations (`HasTwistFEPair`)
   for moduli `1 ≤ q ≤ ⌊√N⌋` at reduced conductor `M_q = (N / gcd(N, q)) q² = lcm(N, q²)` hold
   if and only if `F(τ) = ∑_{n ≥ 1} A_n e^{2π i n τ}` defines a genuine holomorphic cusp form
   `F : CuspForm ((Gamma0 N).map (mapGL ℝ)) (2 * m_k)` satisfying all `2^{ω(N)}` Atkin–Lehner
   involution equations `F ∣[2 * m_k] w_d^{(N)} = η(d) • F` (`d ∣ N`); moreover, the `q ≤ ⌊√N⌋`
   functional equations automatically imply `HasTwistFEPair` for **every** modulus `q ≥ 1`.
   This improves Razar's `q ≤ N²` bound (Trans. Amer. Math. Soc. **231** (1977), 489–495) to
   `q ≤ ⌊√N⌋` on the Atkin–Lehner eigenspace and extends the prime-level `N = p` (`q < √p`)
   converse theorem of Booker–Lee–Zubrilina (`arXiv:2611.07921`, Nov 2026) to arbitrary composite
   squarefree levels `N`.
2. **`squarefree_primitive_twist_converse`**:
   For any degree-2 Hecke–Euler product sequence (`IsDegreeTwoEulerProduct N m_k A η`) of
   polynomial growth at any squarefree level `N ≥ 1` and even weight `k = 2 m_k ≥ 2`, assuming
   entireness, finite order in vertical strips, and standard Weil–Atkin–Lehner–Li functional
   equations **only for primitive Dirichlet characters `ψ` of conductor `1 ≤ q* ≤ ⌊√N⌋`** at
   reduced conductor `M_{q*} = (N / gcd(N, q*)) (q*)²`, `F` defines a genuine cusp form in the
   Atkin–Lehner **newspace** (`CuspForm.trace ((Gamma0 (N / p)).map (mapGL ℝ)) F = 0` for every
   prime `p ∣ N`).
3. **`discriminant_nonvacuity_witness`**:
   Unconditional non-vacuity instantiation on Ramanujan's weight-`12` modular discriminant `Δ` at
   `N = 1`, `m_k = 6`, certifying that the analytic hypotheses (`HasPolyGrowth`,
   `CompletedLSeries`, `HasTwistFEPair`) are inhabited and produce a non-vanishing `CuspForm`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open Complex Real Finset Filter UpperHalfPlane ModularForm Matrix Matrix.SpecialLinearGroup
  CongruenceSubgroup
open scoped ModularForm MatrixGroups Topology

namespace TruthMines.SquarefreeSmallConductorConverse

/-- Period `1` belongs to the strict periods of `(Gamma0 N).map (mapGL ℝ)` for every `N : ℕ`. -/
lemma one_mem_strictPeriods_Gamma0 (N : ℕ) :
    (1 : ℝ) ∈ ((Gamma0 N).map (mapGL ℝ)).strictPeriods := by
  change (1 : ℝ) ∈ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods
  simp

/-- `-1 ∈ GL(2, ℝ)` belongs to `(Gamma0 N).map (mapGL ℝ)` for every `N : ℕ`. -/
lemma neg_one_mem_gamma0_map (N : ℕ) :
    (-1 : GL (Fin 2) ℝ) ∈ (Gamma0 N).map (mapGL ℝ) := by
  refine ⟨(-1 : SL(2, ℤ)), ?_, ?_⟩
  · show (-1 : SL(2, ℤ)) ∈ Gamma0 N
    rw [Gamma0_mem]
    simp
  · apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- Unit translation `transGL 1` belongs to `(Gamma0 N).map (mapGL ℝ)` for every `N : ℕ`. -/
lemma transGL_one_mem_gamma0_map (N : ℕ) :
    transGL 1 ∈ (Gamma0 N).map (mapGL ℝ) := by
  refine ⟨ModularGroup.T, ?_, ?_⟩
  · show ModularGroup.T ∈ Gamma0 N
    rw [Gamma0_mem]
    simp [ModularGroup.T]
  · apply Units.ext
    ext i j
    have hmap : ((mapGL ℝ ModularGroup.T : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j =
        (ModularGroup.T.1 i j : ℝ) := rfl
    rw [hmap]
    fin_cases i <;> fin_cases j <;> simp [ModularGroup.T, transGL]

/-- Full `atkinLehnerGroup N hN` equivariance of `fourierCuspSeries A` from character-sum twist
functional equations (`HasTwistFEPair`) for moduli `1 ≤ q ≤ ⌊√N⌋`. -/
theorem atkinLehner_equivariance_of_hasTwistFEPair
    {N m_k : ℕ} (hN : 0 < N) (hsf : Squarefree N)
    {A η₀ : ℕ → ℂ} (hA : HasPolyGrowth A)
    (hη : ∀ p, p.Prime → p ∣ N → η₀ p = 1 ∨ η₀ p = -1)
    (hFE : ∀ (q : ℕ) (hq1 : 1 ≤ q), q ≤ Nat.sqrt N →
      letI : NeZero q := ⟨Nat.one_le_iff_ne_zero.mp hq1⟩
      ∀ χ : DirichletCharacter ℂ q, HasTwistFEPair N m_k A η₀ q χ) :
    ∀ (g : GL (Fin 2) ℝ) (hg : g ∈ atkinLehnerGroup N hN),
      fourierCuspSeries A ∣[((2 * m_k : ℕ) : ℤ)] g =
        ((atkinLehnerSignHom N hN hsf η₀ hη ⟨g, hg⟩ : ℂˣ) : ℂ) • fourierCuspSeries A := by
  set k : ℤ := ((2 * m_k : ℕ) : ℤ)
  set ρ := atkinLehnerSignHom N hN hsf η₀ hη
  let H : Subgroup (GL (Fin 2) ℝ) :=
    { carrier := {g : GL (Fin 2) ℝ | ∃ hg : g ∈ atkinLehnerGroup N hN,
        fourierCuspSeries A ∣[k] g = ((ρ ⟨g, hg⟩ : ℂˣ) : ℂ) • fourierCuspSeries A}
      one_mem' := by
        refine ⟨Subgroup.one_mem _, ?_⟩
        rw [SlashAction.slash_one]
        have h1 : (⟨1, Subgroup.one_mem _⟩ : atkinLehnerGroup N hN) = 1 := rfl
        rw [h1, map_one, Units.val_one, one_smul]
      mul_mem' := by
        rintro g₁ g₂ ⟨hg₁, h₁⟩ ⟨hg₂, h₂⟩
        refine ⟨Subgroup.mul_mem _ hg₁ hg₂, ?_⟩
        have hdet₂ : 0 < g₂.det.val := by
          rw [atkinLehnerGroup_det_eq_one hg₂]; exact zero_lt_one
        rw [SlashAction.slash_mul, h₁, smul_slash_of_det_pos hdet₂, h₂, smul_smul]
        have hmul : (⟨g₁ * g₂, Subgroup.mul_mem _ hg₁ hg₂⟩ : atkinLehnerGroup N hN) =
            ⟨g₁, hg₁⟩ * ⟨g₂, hg₂⟩ := rfl
        rw [hmul, map_mul, Units.val_mul]
      inv_mem' := by
        rintro g ⟨hg, h⟩
        have hg_inv : g⁻¹ ∈ atkinLehnerGroup N hN := Subgroup.inv_mem _ hg
        refine ⟨hg_inv, ?_⟩
        have hdet_inv : 0 < g⁻¹.det.val := by
          rw [atkinLehnerGroup_det_eq_one hg_inv]; exact zero_lt_one
        have hstep := congr_arg (fun f : ℍ → ℂ => f ∣[k] g⁻¹) h
        rw [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one,
          smul_slash_of_det_pos hdet_inv] at hstep
        have h_inv_elem : (⟨g⁻¹, hg_inv⟩ : atkinLehnerGroup N hN) = (⟨g, hg⟩)⁻¹ := rfl
        have hcancel : ((ρ ⟨g⁻¹, hg_inv⟩ : ℂˣ) : ℂ) * ((ρ ⟨g, hg⟩ : ℂˣ) : ℂ) = 1 := by
          rw [h_inv_elem, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
        calc fourierCuspSeries A ∣[k] g⁻¹
          _ = (1 : ℂ) • (fourierCuspSeries A ∣[k] g⁻¹) := (one_smul ℂ _).symm
          _ = (((ρ ⟨g⁻¹, hg_inv⟩ : ℂˣ) : ℂ) * ((ρ ⟨g, hg⟩ : ℂˣ) : ℂ)) •
                (fourierCuspSeries A ∣[k] g⁻¹) := by rw [hcancel]
          _ = ((ρ ⟨g⁻¹, hg_inv⟩ : ℂˣ) : ℂ) •
                (((ρ ⟨g, hg⟩ : ℂˣ) : ℂ) • (fourierCuspSeries A ∣[k] g⁻¹)) := (smul_smul _ _ _).symm
          _ = ((ρ ⟨g⁻¹, hg_inv⟩ : ℂˣ) : ℂ) • fourierCuspSeries A := by rw [← hstep] }
  have hH_eq : H = atkinLehnerGroup N hN := by
    refine atkinLehnerGroup_eq_of_small_denominators N hN hsf
      (fun g hgH => hgH.1) ?_ ?_ ?_
    · -- `-1 ∈ H`
      have h_g0 : (-1 : GL (Fin 2) ℝ) ∈ (Gamma0 N).map (mapGL ℝ) := neg_one_mem_gamma0_map N
      have h_al : (-1 : GL (Fin 2) ℝ) ∈ atkinLehnerGroup N hN :=
        gamma0_le_atkinLehnerGroup N hN h_g0
      refine ⟨h_al, ?_⟩
      have hk_even : Even k := ⟨(m_k : ℤ), by dsimp [k]; omega⟩
      rw [fourierCuspSeries_slash_neg_one A hk_even]
      have hcd : cosetDivisor ⟨-1, h_al⟩ = 1 :=
        cosetDivisor_eq_of_mem _ ((isAtkinLehnerCoset_one_iff N _).mpr h_g0)
      have hρ : ((ρ ⟨-1, h_al⟩ : ℂˣ) : ℂ) = 1 := by
        change extendSign η₀ (cosetDivisor ⟨-1, h_al⟩) = 1
        rw [hcd, extendSign_one]
      rw [hρ, one_smul]
    · -- `transGL 1 ∈ H`
      have h_g0 : transGL 1 ∈ (Gamma0 N).map (mapGL ℝ) := transGL_one_mem_gamma0_map N
      have h_al : transGL 1 ∈ atkinLehnerGroup N hN :=
        gamma0_le_atkinLehnerGroup N hN h_g0
      refine ⟨h_al, ?_⟩
      have hslashT : fourierCuspSeries A ∣[k] transGL 1 = fourierCuspSeries A := by
        simpa using fourierCuspSeries_slash_transGL A k 1
      rw [hslashT]
      have hcd : cosetDivisor ⟨transGL 1, h_al⟩ = 1 :=
        cosetDivisor_eq_of_mem _ ((isAtkinLehnerCoset_one_iff N _).mpr h_g0)
      have hρ : ((ρ ⟨transGL 1, h_al⟩ : ℂˣ) : ℂ) = 1 := by
        change extendSign η₀ (cosetDivisor ⟨transGL 1, h_al⟩) = 1
        rw [hcd, extendSign_one]
      rw [hρ, one_smul]
    · -- `smallDenomElem N hN q hq1 a b ∈ H` for `1 ≤ q ≤ Nat.sqrt N`
      intro q hq1 hqQ a b _ha _hb hcong
      let _ : NeZero q := ⟨Nat.one_le_iff_ne_zero.mp hq1⟩
      set N₁ : ℕ := N / Nat.gcd N q
      have hN₁_dvd : N₁ ∣ N := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left N q)
      have hcoset : IsAtkinLehnerCoset N N₁ (smallDenomElem N hN q hq1 a b) :=
        smallDenomElem_mem_coset N hN hsf q hq1 a b hcong
      have h_al : smallDenomElem N hN q hq1 a b ∈ atkinLehnerGroup N hN :=
        mem_atkinLehnerGroup_iff.mpr ⟨N₁, hN₁_dvd, hcoset⟩
      refine ⟨h_al, ?_⟩
      have hcd : cosetDivisor ⟨smallDenomElem N hN q hq1 a b, h_al⟩ = N₁ :=
        cosetDivisor_eq_of_mem _ hcoset
      have hρ : ((ρ ⟨smallDenomElem N hN q hq1 a b, h_al⟩ : ℂˣ) : ℂ) = extendSign η₀ N₁ := by
        change extendSign η₀ (cosetDivisor ⟨smallDenomElem N hN q hq1 a b, h_al⟩) = extendSign η₀ N₁
        rw [hcd]
      rw [hρ]
      refine smallDenomElem_slash_of_charTwist_fricke hN hA hq1 ?_ a b hcong
      dsimp only
      intro χ
      obtain ⟨Λ, Λ_inv, hΛ, hΛ_inv, hfeq⟩ := hFE q hq1 hqQ χ
      have hN₁_pos : 0 < N₁ :=
        Nat.div_pos (Nat.le_of_dvd hN (Nat.gcd_dvd_left N q)) (Nat.gcd_pos_of_pos_left q hN)
      have hM_pos : 0 < N₁ * (q * q) := Nat.mul_pos hN₁_pos (Nat.mul_pos hq1 hq1)
      have hfricke := hecke_paired_fricke_slash hM_pos
        (hA.charTwist q χ) (hA.charTwist q χ⁻¹) hΛ hΛ_inv hfeq
      have hI_cancel :
          Complex.I ^ (-k) * (Complex.I ^ k * extendSign η₀ N₁ * χ⁻¹ (-(N₁ : ZMod q))) =
            extendSign η₀ N₁ * χ⁻¹ (-(N₁ : ZMod q)) := by
        have hI1 : Complex.I ^ (-k) * Complex.I ^ k = 1 := by
          rw [← zpow_add₀ Complex.I_ne_zero, neg_add_cancel, zpow_zero]
        calc Complex.I ^ (-k) * (Complex.I ^ k * extendSign η₀ N₁ * χ⁻¹ (-(N₁ : ZMod q)))
          _ = (Complex.I ^ (-k) * Complex.I ^ k) * (extendSign η₀ N₁ * χ⁻¹ (-(N₁ : ZMod q))) := by
              ring
          _ = extendSign η₀ N₁ * χ⁻¹ (-(N₁ : ZMod q)) := by rw [hI1, one_mul]
      dsimp [k] at hfricke hI_cancel ⊢
      rwa [hI_cancel] at hfricke
  intro g hg
  have hgH : g ∈ H := by rwa [hH_eq]
  rcases hgH with ⟨_, h⟩
  exact h

/-- Conversely, any `CuspForm ((Gamma0 N).map (mapGL ℝ)) k` satisfying the `2^{ω(N)}` canonical
Atkin–Lehner involution equations transforms under the entire `atkinLehnerGroup N hN` via
`atkinLehnerSignHom`. -/
lemma atkinLehner_equivariance_of_canonical_cuspForm
    {N : ℕ} (hN : 0 < N) [NeZero N] (hsf : Squarefree N) {k : ℤ}
    {η₀ : ℕ → ℂ} (hη : ∀ p, p.Prime → p ∣ N → η₀ p = 1 ∨ η₀ p = -1)
    (F : CuspForm ((Gamma0 N).map (mapGL ℝ)) k)
    (hAL : ∀ (d : ℕ) (hd : d ∣ N),
      (F : ℍ → ℂ) ∣[k] canonicalAtkinLehner N hN hsf d hd = extendSign η₀ d • (F : ℍ → ℂ)) :
    ∀ (g : GL (Fin 2) ℝ) (hg : g ∈ atkinLehnerGroup N hN),
      (F : ℍ → ℂ) ∣[k] g =
        ((atkinLehnerSignHom N hN hsf η₀ hη ⟨g, hg⟩ : ℂˣ) : ℂ) • (F : ℍ → ℂ) := by
  intro g hg
  set d : ℕ := cosetDivisor ⟨g, hg⟩
  have hd : d ∣ N := cosetDivisor_dvd ⟨g, hg⟩
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hN
  set w_d : GL (Fin 2) ℝ := canonicalAtkinLehner N hN hsf d hd
  have hg_coset : IsAtkinLehnerCoset N d g := cosetDivisor_spec ⟨g, hg⟩
  have hw_coset : IsAtkinLehnerCoset N d w_d := canonicalAtkinLehner_mem_coset N hN hsf d hd
  have hsymm_self : symmDiv d d = 1 := by
    dsimp [symmDiv]
    rw [Nat.gcd_self, Nat.div_self hd_pos, mul_one]
  have hγ_coset : IsAtkinLehnerCoset N 1 (g * w_d⁻¹) := by
    rw [← hsymm_self]
    exact isAtkinLehnerCoset_mul hg_coset (isAtkinLehnerCoset_inv hw_coset)
  have hγ_mem : g * w_d⁻¹ ∈ (Gamma0 N).map (mapGL ℝ) :=
    (isAtkinLehnerCoset_one_iff N _).mp hγ_coset
  have hg_fac : g = (g * w_d⁻¹) * w_d := (inv_mul_cancel_right g w_d).symm
  have hslash_γ : (F : ℍ → ℂ) ∣[k] (g * w_d⁻¹) = (F : ℍ → ℂ) := F.slash_action_eq' _ hγ_mem
  conv_lhs => rw [hg_fac]
  rw [SlashAction.slash_mul, hslash_γ, hAL d hd]
  rfl

/-- Necessity direction: equivariance of `fourierCuspSeries A` under `atkinLehnerGroup N hN` implies
`HasTwistFEPair N m_k A η₀ q χ` for **every** modulus `q ≥ 1` and **every** `χ : DirichletCharacter ℂ q`. -/
theorem hasTwistFEPair_of_atkinLehner_equivariance
    {N m_k : ℕ} (hN : 0 < N) (hsf : Squarefree N) (hm_k : 1 ≤ m_k)
    {A η₀ : ℕ → ℂ} (hA : HasPolyGrowth A)
    (hη : ∀ p, p.Prime → p ∣ N → η₀ p = 1 ∨ η₀ p = -1)
    (hslash : ∀ (g : GL (Fin 2) ℝ) (hg : g ∈ atkinLehnerGroup N hN),
      fourierCuspSeries A ∣[((2 * m_k : ℕ) : ℤ)] g =
        ((atkinLehnerSignHom N hN hsf η₀ hη ⟨g, hg⟩ : ℂˣ) : ℂ) • fourierCuspSeries A)
    (q : ℕ) (hq1 : 1 ≤ q) [NeZero q] (χ : DirichletCharacter ℂ q) :
    HasTwistFEPair N m_k A η₀ q χ := by
  set k : ℤ := ((2 * m_k : ℕ) : ℤ)
  have hk_pos : 0 < k := by dsimp [k]; omega
  set N₁ : ℕ := N / Nat.gcd N q
  have hN₁_dvd : N₁ ∣ N := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left N q)
  have hN₁_pos : 0 < N₁ :=
    Nat.div_pos (Nat.le_of_dvd hN (Nat.gcd_dvd_left N q)) (Nat.gcd_pos_of_pos_left q hN)
  have hM_pos : 0 < N₁ * (q * q) := Nat.mul_pos hN₁_pos (Nat.mul_pos hq1 hq1)
  have hsmall : ∀ a b : ℤ,
      (q : ℤ) ∣ (-1 - (N₁ : ℤ) * a * b) →
      fourierCuspSeries A ∣[k] smallDenomElem N hN q hq1 a b =
        extendSign η₀ N₁ • fourierCuspSeries A := by
    intro a b hcong
    have hcoset : IsAtkinLehnerCoset N N₁ (smallDenomElem N hN q hq1 a b) :=
      smallDenomElem_mem_coset N hN hsf q hq1 a b hcong
    have h_al : smallDenomElem N hN q hq1 a b ∈ atkinLehnerGroup N hN :=
      mem_atkinLehnerGroup_iff.mpr ⟨N₁, hN₁_dvd, hcoset⟩
    rw [hslash _ h_al]
    have hcd : cosetDivisor ⟨smallDenomElem N hN q hq1 a b, h_al⟩ = N₁ :=
      cosetDivisor_eq_of_mem _ hcoset
    congr 1
    change extendSign η₀ (cosetDivisor ⟨smallDenomElem N hN q hq1 a b, h_al⟩) = extendSign η₀ N₁
    rw [hcd]
  have hfricke := charTwist_fricke_of_smallDenomElem_slash hN hsf hA hq1 hsmall χ
  dsimp only [N₁] at hfricke
  set ε : ℂ := Complex.I ^ k * extendSign η₀ N₁ * χ⁻¹ (-(N₁ : ZMod q))
  have hε_ne : ε ≠ 0 := by
    have hI_ne : Complex.I ^ k ≠ 0 := zpow_ne_zero k Complex.I_ne_zero
    have hη_ne : extendSign η₀ N₁ ≠ 0 := extendSign_ne_zero hη hN₁_dvd hN
    have hcop : Nat.Coprime N₁ q := coprime_div_gcd_of_squarefree hsf q
    have hu_neg : IsUnit (-(N₁ : ZMod q)) := ((ZMod.isUnit_iff_coprime N₁ q).mpr hcop).neg
    have hχ_ne : χ⁻¹ (-(N₁ : ZMod q)) ≠ 0 := by
      rcases hu_neg with ⟨u, hu⟩
      rw [← hu]
      intro h0
      have h1 : χ⁻¹ (u : ZMod q) * χ⁻¹ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := by
        rw [← map_mul, Units.mul_inv, map_one]
      rw [h0, zero_mul] at h1
      exact zero_ne_one h1
    exact mul_ne_zero (mul_ne_zero hI_ne hη_ne) hχ_ne
  have hI_mul : Complex.I ^ (-k) * ε = extendSign η₀ N₁ * χ⁻¹ (-(N₁ : ZMod q)) := by
    dsimp [ε]
    have hI1 : Complex.I ^ (-k) * Complex.I ^ k = 1 := by
      rw [← zpow_add₀ Complex.I_ne_zero, neg_add_cancel, zpow_zero]
    calc Complex.I ^ (-k) * (Complex.I ^ k * extendSign η₀ N₁ * χ⁻¹ (-(N₁ : ZMod q)))
      _ = (Complex.I ^ (-k) * Complex.I ^ k) * (extendSign η₀ N₁ * χ⁻¹ (-(N₁ : ZMod q))) := by ring
      _ = extendSign η₀ N₁ * χ⁻¹ (-(N₁ : ZMod q)) := by rw [hI1, one_mul]
  rw [← hI_mul] at hfricke
  obtain ⟨hΛ, hΛ_inv, hfeq⟩ := completedLSeries_of_fricke_slash hM_pos hk_pos
    (hA.charTwist q χ) (hA.charTwist q χ⁻¹) hε_ne hfricke
  refine ⟨_, _, hΛ, hΛ_inv, fun s => ?_⟩
  simpa [k, ε] using hfeq s

/-- **Squarefree Small-Conductor Character-Sum Converse Theorem (Without Euler Product)**:
for any squarefree level `N ≥ 1`, even weight `k = 2 m_k ≥ 2`, polynomial-growth sequence
`A : ℕ → ℂ` (`A 0 = 0`), and Atkin–Lehner prime signs `η₀ : ℕ → ℂ` (`η₀(p) ∈ {±1}` for prime `p ∣ N`),
if the paired character-sum completed Dirichlet series at reduced conductor
`M_q = (N / gcd(N, q)) q² = lcm(N, q²)` satisfy `HasTwistFEPair N m_k A η₀ q χ` for every modulus
`1 ≤ q ≤ ⌊√N⌋` and every Dirichlet character `χ` mod `q`, then:
1. `F(τ) = ∑_{n ≥ 1} A_n e^{2π i n τ}` defines a genuine holomorphic cusp form
   `F : CuspForm ((Gamma0 N).map (mapGL ℝ)) (2 * m_k)` vanishing at every cusp of `Γ₀(N)`;
2. `F` satisfies all `2^{ω(N)}` canonical Atkin–Lehner involution equations
   `F ∣[2 * m_k] w_d^{(N)} = η₀(d) • F` (`d ∣ N`); and
3. `HasTwistFEPair N m_k A η₀ q χ` automatically holds for **every** modulus `q ≥ 1` and **every**
   Dirichlet character `χ` mod `q`. -/
theorem squarefree_character_sum_converse
    {N m_k : ℕ} (hN : 0 < N) [NeZero N] (hsf : Squarefree N) (hm_k : 1 ≤ m_k)
    {A η₀ : ℕ → ℂ} (hA : HasPolyGrowth A)
    (hη : ∀ p, p.Prime → p ∣ N → η₀ p = 1 ∨ η₀ p = -1)
    (hFE : ∀ (q : ℕ) (hq1 : 1 ≤ q), q ≤ Nat.sqrt N →
      letI : NeZero q := ⟨Nat.one_le_iff_ne_zero.mp hq1⟩
      ∀ χ : DirichletCharacter ℂ q, HasTwistFEPair N m_k A η₀ q χ) :
    ∃ F : CuspForm ((Gamma0 N).map (mapGL ℝ)) ((2 * m_k : ℕ) : ℤ),
      (F : ℍ → ℂ) = fourierCuspSeries A ∧
      (∀ (d : ℕ) (hd : d ∣ N),
        (F : ℍ → ℂ) ∣[((2 * m_k : ℕ) : ℤ)] canonicalAtkinLehner N hN hsf d hd =
          extendSign η₀ d • (F : ℍ → ℂ)) ∧
      (∀ (q : ℕ) (hq1 : 1 ≤ q),
        letI : NeZero q := ⟨Nat.one_le_iff_ne_zero.mp hq1⟩
        ∀ χ : DirichletCharacter ℂ q, HasTwistFEPair N m_k A η₀ q χ) := by
  have hslash := atkinLehner_equivariance_of_hasTwistFEPair hN hsf hA hη hFE
  refine ⟨mkAtkinLehnerCuspForm N hN hsf ((2 * m_k : ℕ) : ℤ) hA η₀ hη hslash,
    mkAtkinLehnerCuspForm_coe N hN hsf ((2 * m_k : ℕ) : ℤ) hA η₀ hη hslash,
    mkAtkinLehnerCuspForm_slash_canonical N hN hsf ((2 * m_k : ℕ) : ℤ) hA η₀ hη hslash,
    fun q hq1 => ?_⟩
  let _ : NeZero q := ⟨Nat.one_le_iff_ne_zero.mp hq1⟩
  intro χ
  exact hasTwistFEPair_of_atkinLehner_equivariance hN hsf hm_k hA hη hslash q hq1 χ

/-- **Exact Bidirectional Characterization of Squarefree Atkin–Lehner Cusp Forms via `q ≤ ⌊√N⌋`
Twists**: for any squarefree level `N ≥ 1`, even weight `k = 2 m_k ≥ 2`, polynomial-growth sequence
`A : ℕ → ℂ`, and prime signs `η₀ : ℕ → ℂ` (`η₀(p) ∈ {±1}` for prime `p ∣ N`), `fourierCuspSeries A`
is a `Γ₀(N)`-cusp form of Atkin–Lehner sign `η₀` if and only if `HasTwistFEPair N m_k A η₀ q χ`
holds for all moduli `1 ≤ q ≤ ⌊√N⌋` and all Dirichlet characters `χ` mod `q`. -/
theorem squarefree_atkinLehner_cuspForm_iff
    {N m_k : ℕ} (hN : 0 < N) [NeZero N] (hsf : Squarefree N) (hm_k : 1 ≤ m_k)
    {A η₀ : ℕ → ℂ} (hA : HasPolyGrowth A)
    (hη : ∀ p, p.Prime → p ∣ N → η₀ p = 1 ∨ η₀ p = -1) :
    (∃ F : CuspForm ((Gamma0 N).map (mapGL ℝ)) ((2 * m_k : ℕ) : ℤ),
      (F : ℍ → ℂ) = fourierCuspSeries A ∧
      ∀ (d : ℕ) (hd : d ∣ N),
        (F : ℍ → ℂ) ∣[((2 * m_k : ℕ) : ℤ)] canonicalAtkinLehner N hN hsf d hd =
          extendSign η₀ d • (F : ℍ → ℂ)) ↔
    (∀ (q : ℕ) (hq1 : 1 ≤ q), q ≤ Nat.sqrt N →
      letI : NeZero q := ⟨Nat.one_le_iff_ne_zero.mp hq1⟩
      ∀ χ : DirichletCharacter ℂ q, HasTwistFEPair N m_k A η₀ q χ) := by
  constructor
  · rintro ⟨F, hF_coe, hAL⟩ q hq1 _hqQ
    let _ : NeZero q := ⟨Nat.one_le_iff_ne_zero.mp hq1⟩
    intro χ
    have hslash_F := atkinLehner_equivariance_of_canonical_cuspForm hN hsf hη F hAL
    have hslash_A : ∀ (g : GL (Fin 2) ℝ) (hg : g ∈ atkinLehnerGroup N hN),
        fourierCuspSeries A ∣[((2 * m_k : ℕ) : ℤ)] g =
          ((atkinLehnerSignHom N hN hsf η₀ hη ⟨g, hg⟩ : ℂˣ) : ℂ) • fourierCuspSeries A := by
      intro g hg
      simpa only [hF_coe] using hslash_F g hg
    exact hasTwistFEPair_of_atkinLehner_equivariance hN hsf hm_k hA hη hslash_A q hq1 χ
  · intro hFE
    obtain ⟨F, hF_coe, hAL, _⟩ := squarefree_character_sum_converse hN hsf hm_k hA hη hFE
    exact ⟨F, hF_coe, hAL⟩

/-- **Squarefree Small-Conductor Primitive-Twist Converse Theorem (With Euler Product → Newform)**:
for any squarefree level `N ≥ 1`, even weight `k = 2 m_k ≥ 2`, polynomial-growth sequence
`A : ℕ → ℂ` satisfying `IsDegreeTwoEulerProduct N m_k A η₀` with prime signs `η₀(p) ∈ {±1}` (`p ∣ N`),
if for every conductor `1 ≤ q* ≤ ⌊√N⌋` and every **primitive** Dirichlet character `ψ` mod `q*`
the completed standard character twists at reduced conductor
`M_{q*} = (N / gcd(N, q*)) (q*)² = lcm(N, (q*)²)` are entire of finite order in vertical strips
and satisfy the classical Weil–Atkin–Lehner–Li functional equation
`Λ(2 m_k - s, A × ψ) = (i^{2 m_k} η₀(N₁) ψ(N₁) τ(ψ)² / q*) Λ(s, A × ψ⁻¹)` (`N₁ = N / gcd(N, q*)`),
then `F(τ) = ∑_{n ≥ 1} A_n e^{2π i n τ}` defines a genuine holomorphic cusp form
`F : CuspForm ((Gamma0 N).map (mapGL ℝ)) (2 * m_k)` satisfying all `2^{ω(N)}` Atkin–Lehner
involution equations **and** lying in the Atkin–Lehner **newspace** (every prime degeneracy trace
`CuspForm.trace ((Gamma0 (N / p)).map (mapGL ℝ)) F` vanishes identically). -/
theorem squarefree_primitive_twist_converse
    {N m_k : ℕ} (hN : 0 < N) [NeZero N] (hsf : Squarefree N) (hm_k : 1 ≤ m_k)
    {A η₀ : ℕ → ℂ} (hA : HasPolyGrowth A)
    (hη : ∀ p, p.Prime → p ∣ N → η₀ p = 1 ∨ η₀ p = -1)
    (hEP : IsDegreeTwoEulerProduct N m_k A η₀)
    (hprim : ∀ (q_star : ℕ) (hq1 : 1 ≤ q_star), q_star ≤ Nat.sqrt N →
      letI : NeZero q_star := ⟨Nat.one_le_iff_ne_zero.mp hq1⟩
      ∀ ψ : DirichletCharacter ℂ q_star, ψ.IsPrimitive →
        let N₁ := N / Nat.gcd N q_star
        let M_q := N₁ * (q_star * q_star)
        ∃ Λ_ψ Λ_ψinv : ℂ → ℂ,
          CompletedLSeries M_q (fun n => ψ (n : ZMod q_star) * A n) Λ_ψ ∧
          CompletedLSeries M_q (fun n => ψ⁻¹ (n : ZMod q_star) * A n) Λ_ψinv ∧
          ∀ s : ℂ, Λ_ψ (((2 * m_k : ℕ) : ℂ) - s) =
            (Complex.I ^ ((2 * m_k : ℕ) : ℤ) * extendSign η₀ N₁ * ψ (N₁ : ZMod q_star) *
              (gaussSum ψ ZMod.stdAddChar) ^ 2 / (q_star : ℂ)) * Λ_ψinv s) :
    ∃ F : CuspForm ((Gamma0 N).map (mapGL ℝ)) ((2 * m_k : ℕ) : ℤ),
      (F : ℍ → ℂ) = fourierCuspSeries A ∧
      (∀ (d : ℕ) (hd : d ∣ N),
        (F : ℍ → ℂ) ∣[((2 * m_k : ℕ) : ℤ)] canonicalAtkinLehner N hN hsf d hd =
          extendSign η₀ d • (F : ℍ → ℂ)) ∧
      (∀ (p : ℕ) (hp : p.Prime) (hpN : p ∣ N),
        letI : NeZero (N / p) :=
          ⟨(Nat.div_pos (Nat.le_of_dvd hN hpN) hp.pos).ne'⟩
        letI : ((Gamma0 N).map (mapGL ℝ)).IsFiniteRelIndex ((Gamma0 (N / p)).map (mapGL ℝ)) :=
          isFiniteRelIndex_of_isArithmetic _ _
        CuspForm.trace ((Gamma0 (N / p)).map (mapGL ℝ)) F = 0) := by
  have hprim_pair : ∀ (q_star : ℕ) (hq1 : 1 ≤ q_star), q_star ≤ Nat.sqrt N →
      letI : NeZero q_star := ⟨Nat.one_le_iff_ne_zero.mp hq1⟩
      ∀ χ_star : DirichletCharacter ℂ q_star, χ_star.IsPrimitive →
        HasTwistFEPair N m_k A η₀ q_star χ_star := by
    intro q_star hq1 hqQ
    let _ : NeZero q_star := ⟨Nat.one_le_iff_ne_zero.mp hq1⟩
    intro χ_star hχ_star
    have hψ_prim : (χ_star⁻¹).IsPrimitive := by
      rw [DirichletCharacter.IsPrimitive] at hχ_star ⊢
      exact χ_star.conductor_inv.trans hχ_star
    exact hasTwistFEPair_of_primitive_std hq1 hχ_star (hprim q_star hq1 hqQ χ_star⁻¹ hψ_prim)
  have hFE_all : ∀ (q : ℕ) (hq1 : 1 ≤ q), q ≤ Nat.sqrt N →
      letI : NeZero q := ⟨Nat.one_le_iff_ne_zero.mp hq1⟩
      ∀ χ : DirichletCharacter ℂ q, HasTwistFEPair N m_k A η₀ q χ := by
    intro q hq1 hqQ
    let _ : NeZero q := ⟨Nat.one_le_iff_ne_zero.mp hq1⟩
    intro χ
    exact eulerProduct_hasTwistFEPair_all hN hsf hm_k hη hEP (Nat.sqrt N)
      hprim_pair q hq1 hqQ χ
  obtain ⟨F, hF_coe, hAL, _⟩ := squarefree_character_sum_converse hN hsf hm_k hA hη hFE_all
  refine ⟨F, hF_coe, hAL, fun p hp hpN => ?_⟩
  let _ : NeZero (N / p) := ⟨(Nat.div_pos (Nat.le_of_dvd hN hpN) hp.pos).ne'⟩
  have hAp : ∀ m : ℕ, A (p * m) = (-η₀ p * (p : ℂ) ^ (m_k - 1)) * A m := by
    intro m
    have h1 := hEP.ramified_pow_mul hp hpN 1 m
    rw [pow_one, pow_one, (hEP.ramified_prime hp hpN).1] at h1
    exact h1
  exact newform_trace_eq_zero hN hsf hm_k hp hpN hA (hη p hp hpN) hAp F hF_coe
    (by simpa only [extendSign_prime hp] using hAL p hpN)

/-- **Unconditional Non-Vacuity Witness (Ramanujan's Modular Discriminant `Δ`, `N = 1`, `k = 12`)**:
certifies unconditionally that the analytic hypotheses (`HasPolyGrowth`, `CompletedLSeries`,
`HasTwistFEPair`) of `squarefree_character_sum_converse` and `squarefree_atkinLehner_cuspForm_iff`
are inhabited by the `q`-expansion coefficients of Ramanujan's modular discriminant `Δ` (`A_Δ 1 = 1`)
and recover a genuinely non-vanishing cusp form `F : CuspForm ((Gamma0 1).map (mapGL ℝ)) 12`. -/
theorem discriminant_nonvacuity_witness :
    ∃ (A_Δ : ℕ → ℂ),
      A_Δ 1 = 1 ∧
      HasPolyGrowth A_Δ ∧
      (∀ (q : ℕ) (hq1 : 1 ≤ q), q ≤ Nat.sqrt 1 →
        letI : NeZero q := ⟨Nat.one_le_iff_ne_zero.mp hq1⟩
        ∀ χ : DirichletCharacter ℂ q, HasTwistFEPair 1 6 A_Δ (fun _ => 1) q χ) ∧
      ∃ F : CuspForm ((Gamma0 1).map (mapGL ℝ)) ((2 * 6 : ℕ) : ℤ),
        (F : ℍ → ℂ) = fourierCuspSeries A_Δ ∧
        (F : ℍ → ℂ) = ModularForm.discriminant ∧
        F ≠ 0 := by
  let Δ_G0 : CuspForm ((Gamma0 1).map (mapGL ℝ)) ((2 * 6 : ℕ) : ℤ) :=
    { toFun := ModularForm.discriminant
      slash_action_eq' := fun g hg => by
        rcases hg with ⟨γ, _, rfl⟩
        exact CuspForm.discriminant.slash_action_eq' (mapGL ℝ γ) ⟨γ, rfl⟩
      holo' := CuspForm.discriminant.holo'
      zero_at_cusps' := fun {c} hc => by
        have hc_SL : IsCusp c 𝒮ℒ :=
          (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z ((Gamma0 1).map (mapGL ℝ))).mp hc
        exact CuspForm.discriminant.zero_at_cusps' hc_SL }
  let A_Δ : ℕ → ℂ := fun n => (qExpansion 1 Δ_G0).coeff n
  have hA_Δ1 : A_Δ 1 = 1 := ModularForm.discriminant_qExpansion_coeff_one
  obtain ⟨hpoly, hfourier⟩ :=
    cuspForm_hasPolyGrowth_and_eq_fourierCuspSeries
      (by norm_num : (0 : ℤ) < ((2 * 6 : ℕ) : ℤ))
      (one_mem_strictPeriods_Gamma0 1) Δ_G0
  have hΔ_coe : (Δ_G0 : ℍ → ℂ) = ModularForm.discriminant := rfl
  have hη1 : ∀ p : ℕ, p.Prime → p ∣ 1 → (1 : ℂ) = 1 ∨ (1 : ℂ) = -1 :=
    fun _ _ _ => Or.inl rfl
  have hAL_Δ : ∀ (d : ℕ) (hd : d ∣ 1),
      (Δ_G0 : ℍ → ℂ) ∣[((2 * 6 : ℕ) : ℤ)] canonicalAtkinLehner 1 Nat.one_pos squarefree_one d hd =
        extendSign (fun _ => 1) d • (Δ_G0 : ℍ → ℂ) := by
    intro d hd
    have hd1 : d = 1 := Nat.eq_one_of_dvd_one hd
    subst hd1
    have hcoset := canonicalAtkinLehner_mem_coset 1 Nat.one_pos squarefree_one 1 (dvd_refl 1)
    have hmem : canonicalAtkinLehner 1 Nat.one_pos squarefree_one 1 (dvd_refl 1) ∈
        (Gamma0 1).map (mapGL ℝ) :=
      (isAtkinLehnerCoset_one_iff 1 _).mp hcoset
    have hslash1 : (Δ_G0 : ℍ → ℂ) ∣[((2 * 6 : ℕ) : ℤ)]
        canonicalAtkinLehner 1 Nat.one_pos squarefree_one 1 (dvd_refl 1) = (Δ_G0 : ℍ → ℂ) :=
      Δ_G0.slash_action_eq' _ hmem
    rw [hslash1, extendSign_one, one_smul]
  have hFE_Δ : ∀ (q : ℕ) (hq1 : 1 ≤ q), q ≤ Nat.sqrt 1 →
      letI : NeZero q := ⟨Nat.one_le_iff_ne_zero.mp hq1⟩
      ∀ χ : DirichletCharacter ℂ q, HasTwistFEPair 1 6 A_Δ (fun _ => 1) q χ :=
    (squarefree_atkinLehner_cuspForm_iff Nat.one_pos squarefree_one (by norm_num : 1 ≤ 6)
      hpoly hη1).mp ⟨Δ_G0, hfourier.symm, hAL_Δ⟩
  obtain ⟨F, hF_coe, _, _⟩ :=
    squarefree_character_sum_converse Nat.one_pos squarefree_one (by norm_num : 1 ≤ 6)
      hpoly hη1 hFE_Δ
  have hF_eq_Δ : (F : ℍ → ℂ) = ModularForm.discriminant := by
    rw [hF_coe, hfourier, hΔ_coe]
  have hF_ne : F ≠ 0 := by
    intro h0
    have hI : (F : ℍ → ℂ) UpperHalfPlane.I = 0 := by
      rw [h0]; rfl
    rw [hF_eq_Δ] at hI
    exact ModularForm.discriminant_ne_zero UpperHalfPlane.I hI
  exact ⟨A_Δ, hA_Δ1, hpoly, hFE_Δ, F, hF_coe, hF_eq_Δ, hF_ne⟩

end TruthMines.SquarefreeSmallConductorConverse
end
