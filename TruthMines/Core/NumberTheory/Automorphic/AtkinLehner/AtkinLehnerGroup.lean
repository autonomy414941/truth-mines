/-
Copyright (c) 2026 Truth Mines Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.NumberTheory.ModularForms.Cusps
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Atkin–Lehner Normalizer Group of `Γ₀(N)`

For any positive integer `N`, we construct the Atkin–Lehner normalizer extension
`atkinLehnerGroup N hN ≤ GL (Fin 2) ℝ` of `(Gamma0 N).map (mapGL ℝ)` via the intrinsic
determinant-one coset parametrization `IsAtkinLehnerCoset N d g` (`d ∣ N`):

`g = (1 / √d) !![d * α, β; N * γ, d * δ]` with `α, β, γ, δ ∈ ℤ` and
`d * α * δ - (N / d) * β * γ = 1`.

A coset for `d ∣ N` is non-empty if and only if `gcd(d, N / d) = 1` (`d` is a Hall divisor of `N`);
when `N` is squarefree, every divisor `d ∣ N` is a Hall divisor, giving the full
`2^{ω(N)}`-coset Atkin–Lehner extension `⊔_{d ∣ N} Γ₀(N) w_d^{(N)}`.

## Main results

Following A. O. L. Atkin and J. Lehner, *Hecke operators on `Γ₀(m)`*, Math. Ann. 185 (1970),
§2 and Lemma 11, and T. Miyake, *Modular Forms* (1989), §4.6:

1. `isAtkinLehnerCoset_mul`, `isAtkinLehnerCoset_inv`, `isAtkinLehnerCoset_disjoint`:
   coset multiplication follows the symmetric-difference divisor `symmDiv d₁ d₂ = d₁ d₂ / gcd(d₁, d₂)²`
   and distinct divisors define disjoint cosets.
2. `atkinLehnerGroup`, `gamma0_le_atkinLehnerGroup`, `gamma0_normal_in_atkinLehnerGroup`,
   `atkinLehnerGroup_sq_mem_gamma0`, `atkinLehnerGroup_comm_mem_gamma0`:
   `(Gamma0 N).map (mapGL ℝ)` is a normal subgroup of `atkinLehnerGroup N hN` and every element
   of `atkinLehnerGroup N hN` squares into `(Gamma0 N).map (mapGL ℝ)`, so the quotient is an
   elementary abelian 2-group.
3. `canonicalAtkinLehner`, `cosetDivisor`, `atkinLehnerSignHom`:
   for squarefree `N`, canonical involutions `w_d^{(N)}` represent each coset `d ∣ N`, and any
   choice of signs `η(p) ∈ {±1}` at prime divisors `p ∣ N` extends uniquely to a multiplicative
   character `atkinLehnerSignHom : atkinLehnerGroup N hN →* ℂˣ` trivial on `Γ₀(N)`.
4. `exists_atkinLehnerGroup_smul_infty_eq`:
   for squarefree `N`, `atkinLehnerGroup N hN` acts transitively on the cusps `ℙ¹(ℚ)` of `Γ₀(N)`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup Set OnePoint
open scoped MatrixGroups

namespace TruthMines.Core.NumberTheory.Automorphic.AtkinLehner

/-- Explicit `GL (Fin 2) ℝ` element attached to integer parameters `(α, β, γ, δ)` for `d > 0`
satisfying `d * α * δ - (N / d) * β * γ = 1`. -/
def mkAtkinLehnerGL (N d : ℕ) (hd_pos : 0 < d)
    (α β γ δ : ℤ) (hdet : (d : ℤ) * α * δ - ((N / d : ℕ) : ℤ) * β * γ = 1) :
    GL (Fin 2) ℝ :=
  let s : ℝ := Real.sqrt (d : ℝ)
  let M : Matrix (Fin 2) (Fin 2) ℝ :=
    !![(α : ℝ) * s, (β : ℝ) / s; ((N / d : ℕ) : ℝ) * (γ : ℝ) * s, (δ : ℝ) * s]
  have hM_det : M.det = 1 := by
    have hs_pos : 0 < (d : ℝ) := by exact_mod_cast hd_pos
    have hs_ne : s ≠ 0 := Real.sqrt_ne_zero'.mpr hs_pos
    have hs_sq : s * s = (d : ℝ) := Real.mul_self_sqrt hs_pos.le
    dsimp [M]
    rw [Matrix.det_fin_two]
    have hdetR : (d : ℝ) * (α : ℝ) * (δ : ℝ) - ((N / d : ℕ) : ℝ) * (β : ℝ) * (γ : ℝ) = 1 := by
      have h1 : (((d : ℤ) * α * δ - ((N / d : ℕ) : ℤ) * β * γ : ℤ) : ℝ) = (1 : ℝ) :=
        by exact_mod_cast hdet
      push_cast at h1
      exact h1
    calc (α : ℝ) * s * ((δ : ℝ) * s) - (β : ℝ) / s * (((N / d : ℕ) : ℝ) * (γ : ℝ) * s)
      _ = (α : ℝ) * (δ : ℝ) * (s * s) - ((N / d : ℕ) : ℝ) * (β : ℝ) * (γ : ℝ) * (s / s) := by ring
      _ = (d : ℝ) * (α : ℝ) * (δ : ℝ) - ((N / d : ℕ) : ℝ) * (β : ℝ) * (γ : ℝ) := by
          rw [hs_sq, div_self hs_ne]; ring
      _ = 1 := hdetR
  Matrix.GeneralLinearGroup.mkOfDetNeZero M (by rw [hM_det]; exact one_ne_zero)

@[simp]
lemma mkAtkinLehnerGL_apply_00 (N d : ℕ) (hd_pos : 0 < d)
    (α β γ δ : ℤ) (hdet : (d : ℤ) * α * δ - ((N / d : ℕ) : ℤ) * β * γ = 1) :
    (mkAtkinLehnerGL N d hd_pos α β γ δ hdet : Matrix (Fin 2) (Fin 2) ℝ) 0 0 =
      (α : ℝ) * Real.sqrt (d : ℝ) := rfl

@[simp]
lemma mkAtkinLehnerGL_apply_01 (N d : ℕ) (hd_pos : 0 < d)
    (α β γ δ : ℤ) (hdet : (d : ℤ) * α * δ - ((N / d : ℕ) : ℤ) * β * γ = 1) :
    (mkAtkinLehnerGL N d hd_pos α β γ δ hdet : Matrix (Fin 2) (Fin 2) ℝ) 0 1 =
      (β : ℝ) / Real.sqrt (d : ℝ) := rfl

@[simp]
lemma mkAtkinLehnerGL_apply_10 (N d : ℕ) (hd_pos : 0 < d)
    (α β γ δ : ℤ) (hdet : (d : ℤ) * α * δ - ((N / d : ℕ) : ℤ) * β * γ = 1) :
    (mkAtkinLehnerGL N d hd_pos α β γ δ hdet : Matrix (Fin 2) (Fin 2) ℝ) 1 0 =
      ((N / d : ℕ) : ℝ) * (γ : ℝ) * Real.sqrt (d : ℝ) := rfl

@[simp]
lemma mkAtkinLehnerGL_apply_11 (N d : ℕ) (hd_pos : 0 < d)
    (α β γ δ : ℤ) (hdet : (d : ℤ) * α * δ - ((N / d : ℕ) : ℤ) * β * γ = 1) :
    (mkAtkinLehnerGL N d hd_pos α β γ δ hdet : Matrix (Fin 2) (Fin 2) ℝ) 1 1 =
      (δ : ℝ) * Real.sqrt (d : ℝ) := rfl

@[simp]
lemma mkAtkinLehnerGL_det (N d : ℕ) (hd_pos : 0 < d)
    (α β γ δ : ℤ) (hdet : (d : ℤ) * α * δ - ((N / d : ℕ) : ℤ) * β * γ = 1) :
    (mkAtkinLehnerGL N d hd_pos α β γ δ hdet).det.val = 1 := by
  have hs_pos : 0 < (d : ℝ) := by exact_mod_cast hd_pos
  have hs_ne : Real.sqrt (d : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hs_pos
  have hs_sq : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) := Real.mul_self_sqrt hs_pos.le
  have hdetR : (d : ℝ) * (α : ℝ) * (δ : ℝ) - ((N / d : ℕ) : ℝ) * (β : ℝ) * (γ : ℝ) = 1 := by
    have h1 : (((d : ℤ) * α * δ - ((N / d : ℕ) : ℤ) * β * γ : ℤ) : ℝ) = (1 : ℝ) :=
      by exact_mod_cast hdet
    push_cast at h1
    exact h1
  rw [GeneralLinearGroup.val_det_apply, Matrix.det_fin_two,
    mkAtkinLehnerGL_apply_00, mkAtkinLehnerGL_apply_01,
    mkAtkinLehnerGL_apply_10, mkAtkinLehnerGL_apply_11]
  calc (α : ℝ) * Real.sqrt (d : ℝ) * ((δ : ℝ) * Real.sqrt (d : ℝ)) -
        (β : ℝ) / Real.sqrt (d : ℝ) * (((N / d : ℕ) : ℝ) * (γ : ℝ) * Real.sqrt (d : ℝ))
    _ = (α : ℝ) * (δ : ℝ) * (Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ)) -
        ((N / d : ℕ) : ℝ) * (β : ℝ) * (γ : ℝ) * (Real.sqrt (d : ℝ) / Real.sqrt (d : ℝ)) := by ring
    _ = (d : ℝ) * (α : ℝ) * (δ : ℝ) - ((N / d : ℕ) : ℝ) * (β : ℝ) * (γ : ℝ) := by
        rw [hs_sq, div_self hs_ne]; ring
    _ = 1 := hdetR

/-- Intrinsic predicate for `g ∈ Γ₀(N) w_d` inside `GL (Fin 2) ℝ`. -/
def IsAtkinLehnerCoset (N d : ℕ) (g : GL (Fin 2) ℝ) : Prop :=
  ∃ (hd_pos : 0 < d) (_hd_dvd : d ∣ N) (α β γ δ : ℤ)
    (hdet : (d : ℤ) * α * δ - ((N / d : ℕ) : ℤ) * β * γ = 1),
    g = mkAtkinLehnerGL N d hd_pos α β γ δ hdet

lemma isAtkinLehnerCoset_one_iff (N : ℕ) (g : GL (Fin 2) ℝ) :
    IsAtkinLehnerCoset N 1 g ↔ g ∈ (Gamma0 N).map (mapGL ℝ) := by
  constructor
  · rintro ⟨_, _, α, β, γ, δ, hdet, rfl⟩
    simp only [Nat.div_one, Nat.cast_one, one_mul] at hdet
    let A : Matrix (Fin 2) (Fin 2) ℤ := !![α, β; (N : ℤ) * γ, δ]
    have hAdet : A.det = 1 := by
      dsimp [A]
      rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_fin_one, Matrix.cons_val_one]
      linarith
    let γ_sl : SL(2, ℤ) := ⟨A, hAdet⟩
    have hγ0 : γ_sl ∈ Gamma0 N := by
      rw [Gamma0_mem]
      change (((N : ℤ) * γ : ℤ) : ZMod N) = 0
      simp
    refine Subgroup.mem_map.mpr ⟨γ_sl, hγ0, ?_⟩
    apply Units.ext
    ext i j
    change (A i j : ℝ) = _
    fin_cases i <;> fin_cases j <;> simp [A]
  · intro hg
    obtain ⟨γ_sl, hγ0, rfl⟩ := Subgroup.mem_map.mp hg
    rw [Gamma0_mem] at hγ0
    have hdvd : (N : ℤ) ∣ γ_sl.1 1 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (γ_sl.1 1 0) N).mp hγ0
    obtain ⟨c, hc⟩ := hdvd
    have hdet : (1 : ℤ) * (γ_sl.1 0 0) * (γ_sl.1 1 1) -
        ((N / 1 : ℕ) : ℤ) * (γ_sl.1 0 1) * c = 1 := by
      have h1 := γ_sl.2
      rw [Matrix.det_fin_two, hc] at h1
      simp only [Nat.div_one, one_mul]
      linarith
    refine ⟨Nat.one_pos, one_dvd N, γ_sl.1 0 0, γ_sl.1 0 1, c, γ_sl.1 1 1, hdet, ?_⟩
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mapGL_coe_matrix, hc]

lemma isAtkinLehnerCoset_inv {N d : ℕ} {g : GL (Fin 2) ℝ}
    (hg : IsAtkinLehnerCoset N d g) : IsAtkinLehnerCoset N d g⁻¹ := by
  rcases hg with ⟨hd_pos, hd_dvd, α, β, γ, δ, hdet, rfl⟩
  have hdet' : (d : ℤ) * δ * α - ((N / d : ℕ) : ℤ) * (-β) * (-γ) = 1 := by linarith
  refine ⟨hd_pos, hd_dvd, δ, -β, -γ, α, hdet', ?_⟩
  apply mul_left_cancel (a := mkAtkinLehnerGL N d hd_pos α β γ δ hdet)
  rw [mul_inv_cancel]
  have hs_pos : 0 < (d : ℝ) := by exact_mod_cast hd_pos
  have hs_ne : Real.sqrt (d : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hs_pos
  have hs_sq : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) := Real.mul_self_sqrt hs_pos.le
  have hdetR : (d : ℝ) * (α : ℝ) * (δ : ℝ) - ((N / d : ℕ) : ℝ) * (β : ℝ) * (γ : ℝ) = 1 := by
    have h1 : (((d : ℤ) * α * δ - ((N / d : ℕ) : ℤ) * β * γ : ℤ) : ℝ) = (1 : ℝ) :=
      by exact_mod_cast hdet
    push_cast at h1
    exact h1
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Units.val_one, Matrix.one_apply_eq, Units.val_mul, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.isValue, mkAtkinLehnerGL_apply_00, mkAtkinLehnerGL_apply_01,
      mkAtkinLehnerGL_apply_10, Int.cast_neg]
    symm
    calc (α : ℝ) * Real.sqrt (d : ℝ) * ((δ : ℝ) * Real.sqrt (d : ℝ)) +
          (β : ℝ) / Real.sqrt (d : ℝ) * (((N / d : ℕ) : ℝ) * -(γ : ℝ) * Real.sqrt (d : ℝ))
      _ = (α : ℝ) * (δ : ℝ) * (Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ)) -
          ((N / d : ℕ) : ℝ) * (β : ℝ) * (γ : ℝ) * (Real.sqrt (d : ℝ) / Real.sqrt (d : ℝ)) := by ring
      _ = 1 := by rw [hs_sq, div_self hs_ne]; linarith
  · simp only [Fin.zero_eta, Fin.mk_one, Units.val_one, Fin.isValue, Units.val_mul,
      Matrix.mul_apply, Fin.sum_univ_two, mkAtkinLehnerGL_apply_00, mkAtkinLehnerGL_apply_01,
      mkAtkinLehnerGL_apply_11, Int.cast_neg]
    change (0 : ℝ) = _
    ring
  · simp only [Fin.zero_eta, Fin.mk_one, Units.val_one, Fin.isValue, Units.val_mul,
      Matrix.mul_apply, Fin.sum_univ_two, mkAtkinLehnerGL_apply_10, mkAtkinLehnerGL_apply_11,
      mkAtkinLehnerGL_apply_00, Int.cast_neg]
    change (0 : ℝ) = _
    ring
  · simp only [Fin.mk_one, Units.val_one, Matrix.one_apply_eq, Units.val_mul, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.isValue, mkAtkinLehnerGL_apply_10, mkAtkinLehnerGL_apply_11,
      mkAtkinLehnerGL_apply_01, Int.cast_neg]
    symm
    calc ((N / d : ℕ) : ℝ) * (γ : ℝ) * Real.sqrt (d : ℝ) * (-(β : ℝ) / Real.sqrt (d : ℝ)) +
          (δ : ℝ) * Real.sqrt (d : ℝ) * ((α : ℝ) * Real.sqrt (d : ℝ))
      _ = (α : ℝ) * (δ : ℝ) * (Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ)) -
          ((N / d : ℕ) : ℝ) * (β : ℝ) * (γ : ℝ) * (Real.sqrt (d : ℝ) / Real.sqrt (d : ℝ)) := by ring
      _ = 1 := by rw [hs_sq, div_self hs_ne]; linarith

/-- Symmetric-difference divisor `(d₁ * d₂) / gcd(d₁, d₂)^2` for Atkin–Lehner coset multiplication. -/
def symmDiv (d₁ d₂ : ℕ) : ℕ :=
  (d₁ / Nat.gcd d₁ d₂) * (d₂ / Nat.gcd d₁ d₂)

lemma symmDiv_pos {d₁ d₂ : ℕ} (h₁ : 0 < d₁) (h₂ : 0 < d₂) : 0 < symmDiv d₁ d₂ := by
  have hg : 0 < Nat.gcd d₁ d₂ := Nat.gcd_pos_of_pos_left d₂ h₁
  exact Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd h₁ (Nat.gcd_dvd_left d₁ d₂)) hg)
    (Nat.div_pos (Nat.le_of_dvd h₂ (Nat.gcd_dvd_right d₁ d₂)) hg)

lemma symmDiv_self {d : ℕ} (hd : 0 < d) : symmDiv d d = 1 := by
  simp [symmDiv, Nat.gcd_self, Nat.div_self hd]

@[simp]
lemma symmDiv_one_right (d : ℕ) : symmDiv d 1 = d := by
  simp [symmDiv]

@[simp]
lemma symmDiv_one_left (d : ℕ) : symmDiv 1 d = d := by
  simp [symmDiv]

lemma symmDiv_comm (d₁ d₂ : ℕ) : symmDiv d₁ d₂ = symmDiv d₂ d₁ := by
  dsimp [symmDiv]
  rw [Nat.gcd_comm, mul_comm]

lemma symmDiv_dvd {N d₁ d₂ : ℕ} (hd₁ : d₁ ∣ N) (hd₂ : d₂ ∣ N) :
    Nat.gcd d₁ d₂ * symmDiv d₁ d₂ ∣ N := by
  have hlcm : Nat.lcm d₁ d₂ ∣ N := Nat.lcm_dvd hd₁ hd₂
  suffices h_eq : Nat.gcd d₁ d₂ * symmDiv d₁ d₂ = Nat.lcm d₁ d₂ by
    rwa [h_eq]
  rcases eq_or_ne d₁ 0 with rfl | h1
  · simp [symmDiv]
  rcases eq_or_ne d₂ 0 with rfl | h2
  · simp [symmDiv]
  have hg_pos : 0 < Nat.gcd d₁ d₂ := Nat.gcd_pos_of_pos_left d₂ (Nat.pos_of_ne_zero h1)
  have hmul1 : (d₁ / Nat.gcd d₁ d₂) * Nat.gcd d₁ d₂ = d₁ :=
    Nat.div_mul_cancel (Nat.gcd_dvd_left d₁ d₂)
  have hmul2 : (d₂ / Nat.gcd d₁ d₂) * Nat.gcd d₁ d₂ = d₂ :=
    Nat.div_mul_cancel (Nat.gcd_dvd_right d₁ d₂)
  apply Nat.mul_right_cancel hg_pos
  calc Nat.gcd d₁ d₂ * symmDiv d₁ d₂ * Nat.gcd d₁ d₂
    _ = ((d₁ / Nat.gcd d₁ d₂) * Nat.gcd d₁ d₂) * ((d₂ / Nat.gcd d₁ d₂) * Nat.gcd d₁ d₂) := by
        dsimp [symmDiv]; ring
    _ = d₁ * d₂ := by rw [hmul1, hmul2]
    _ = Nat.lcm d₁ d₂ * Nat.gcd d₁ d₂ := by rw [Nat.lcm_mul_gcd]

lemma isAtkinLehnerCoset_mul {N d₁ d₂ : ℕ} {g₁ g₂ : GL (Fin 2) ℝ}
    (hg₁ : IsAtkinLehnerCoset N d₁ g₁) (hg₂ : IsAtkinLehnerCoset N d₂ g₂) :
    IsAtkinLehnerCoset N (symmDiv d₁ d₂) (g₁ * g₂) := by
  rcases hg₁ with ⟨hd₁_pos, hd₁_dvd, α₁, β₁, γ₁, δ₁, hdet₁, rfl⟩
  rcases hg₂ with ⟨hd₂_pos, hd₂_dvd, α₂, β₂, γ₂, δ₂, hdet₂, rfl⟩
  let m : ℕ := Nat.gcd d₁ d₂
  have hm_pos : 0 < m := Nat.gcd_pos_of_pos_left d₂ hd₁_pos
  let u₁ : ℕ := d₁ / m
  let u₂ : ℕ := d₂ / m
  let d₃ : ℕ := symmDiv d₁ d₂
  have hd₃_eq : d₃ = u₁ * u₂ := rfl
  have hd₁_eq : d₁ = m * u₁ := (Nat.mul_div_cancel' (Nat.gcd_dvd_left d₁ d₂)).symm
  have hd₂_eq : d₂ = m * u₂ := (Nat.mul_div_cancel' (Nat.gcd_dvd_right d₁ d₂)).symm
  have hd₃_pos : 0 < d₃ := symmDiv_pos hd₁_pos hd₂_pos
  have hmd₃_dvd : m * d₃ ∣ N := symmDiv_dvd hd₁_dvd hd₂_dvd
  have hd₃_dvd : d₃ ∣ N := dvd_trans (dvd_mul_left d₃ m) hmd₃_dvd
  let r : ℕ := N / (m * d₃)
  have hN_eq : N = m * d₃ * r := (Nat.mul_div_cancel' hmd₃_dvd).symm
  have hNd₁ : N / d₁ = u₂ * r := by
    have : N = d₁ * (u₂ * r) := by rw [hN_eq, hd₁_eq, hd₃_eq]; ring
    rw [this, Nat.mul_div_right _ hd₁_pos]
  have hNd₂ : N / d₂ = u₁ * r := by
    have : N = d₂ * (u₁ * r) := by rw [hN_eq, hd₂_eq, hd₃_eq]; ring
    rw [this, Nat.mul_div_right _ hd₂_pos]
  have hNd₃ : N / d₃ = m * r := by
    have : N = d₃ * (m * r) := by rw [hN_eq]; ring
    rw [this, Nat.mul_div_right _ hd₃_pos]
  let α₃ : ℤ := (m : ℤ) * α₁ * α₂ + (r : ℤ) * β₁ * γ₂
  let β₃ : ℤ := (u₁ : ℤ) * α₁ * β₂ + (u₂ : ℤ) * β₁ * δ₂
  let γ₃ : ℤ := (u₂ : ℤ) * γ₁ * α₂ + (u₁ : ℤ) * δ₁ * γ₂
  let δ₃ : ℤ := (r : ℤ) * γ₁ * β₂ + (m : ℤ) * δ₁ * δ₂
  have hdet₃ : (d₃ : ℤ) * α₃ * δ₃ - ((N / d₃ : ℕ) : ℤ) * β₃ * γ₃ = 1 := by
    rw [hNd₁] at hdet₁
    rw [hNd₂] at hdet₂
    rw [hNd₃, hd₃_eq]
    rw [hd₁_eq] at hdet₁
    rw [hd₂_eq] at hdet₂
    push_cast at hdet₁ hdet₂ ⊢
    dsimp [α₃, β₃, γ₃, δ₃]
    calc ((u₁ : ℤ) * (u₂ : ℤ)) * ((m : ℤ) * α₁ * α₂ + (r : ℤ) * β₁ * γ₂) *
            ((r : ℤ) * γ₁ * β₂ + (m : ℤ) * δ₁ * δ₂) -
          ((m : ℤ) * (r : ℤ)) * ((u₁ : ℤ) * α₁ * β₂ + (u₂ : ℤ) * β₁ * δ₂) *
            ((u₂ : ℤ) * γ₁ * α₂ + (u₁ : ℤ) * δ₁ * γ₂)
      _ = ((m : ℤ) * (u₁ : ℤ) * α₁ * δ₁ - (u₂ : ℤ) * (r : ℤ) * β₁ * γ₁) *
          ((m : ℤ) * (u₂ : ℤ) * α₂ * δ₂ - (u₁ : ℤ) * (r : ℤ) * β₂ * γ₂) := by ring
      _ = 1 * 1 := by rw [hdet₁, hdet₂]
      _ = 1 := one_mul 1
  refine ⟨hd₃_pos, hd₃_dvd, α₃, β₃, γ₃, δ₃, hdet₃, ?_⟩
  have hs₁ : Real.sqrt (d₁ : ℝ) = Real.sqrt (m : ℝ) * Real.sqrt (u₁ : ℝ) := by
    rw [hd₁_eq, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg m)]
  have hs₂ : Real.sqrt (d₂ : ℝ) = Real.sqrt (m : ℝ) * Real.sqrt (u₂ : ℝ) := by
    rw [hd₂_eq, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg m)]
  have hs₃ : Real.sqrt (d₃ : ℝ) = Real.sqrt (u₁ : ℝ) * Real.sqrt (u₂ : ℝ) := by
    rw [hd₃_eq, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg u₁)]
  have hsm_ne : Real.sqrt (m : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by exact_mod_cast hm_pos)
  have hsu₁_ne : Real.sqrt (u₁ : ℝ) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (by exact_mod_cast (Nat.pos_of_mul_pos_right (hd₃_eq ▸ hd₃_pos)))
  have hsu₂_ne : Real.sqrt (u₂ : ℝ) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (by exact_mod_cast (Nat.pos_of_mul_pos_left (hd₃_eq ▸ hd₃_pos)))
  have hsm_sq : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m)
  have hsu₁_sq : Real.sqrt (u₁ : ℝ) ^ 2 = (u₁ : ℝ) := Real.sq_sqrt (Nat.cast_nonneg u₁)
  have hsu₂_sq : Real.sqrt (u₂ : ℝ) ^ 2 = (u₂ : ℝ) := Real.sq_sqrt (Nat.cast_nonneg u₂)
  dsimp only [d₃] at hs₃ hNd₃
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      mkAtkinLehnerGL_apply_00, mkAtkinLehnerGL_apply_01, mkAtkinLehnerGL_apply_10,
      hNd₂, hs₁, hs₂, hs₃]
    dsimp only [α₃]
    push_cast
    field_simp [hsm_ne, hsu₁_ne]
    ring_nf
    simp only [hsm_sq, hsu₁_sq]
    ring
  · simp only [Fin.zero_eta, Fin.mk_one, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.isValue, mkAtkinLehnerGL_apply_00, mkAtkinLehnerGL_apply_01, mkAtkinLehnerGL_apply_11,
      hs₁, hs₂, hs₃]
    dsimp only [β₃]
    push_cast
    field_simp [hsm_ne, hsu₁_ne, hsu₂_ne]
    ring_nf
    simp only [hsu₁_sq, hsu₂_sq]
    ring
  · simp only [Fin.zero_eta, Fin.mk_one, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.isValue, mkAtkinLehnerGL_apply_10, mkAtkinLehnerGL_apply_11, mkAtkinLehnerGL_apply_00,
      hNd₁, hNd₂, hNd₃, hs₁, hs₂, hs₃]
    dsimp only [γ₃]
    push_cast
    ring_nf
    simp only [hsm_sq]
    ring
  · simp only [Fin.mk_one, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      mkAtkinLehnerGL_apply_10, mkAtkinLehnerGL_apply_11, mkAtkinLehnerGL_apply_01,
      hNd₁, hs₁, hs₂, hs₃]
    dsimp only [δ₃]
    push_cast
    field_simp [hsm_ne, hsu₂_ne]
    ring_nf
    simp only [hsm_sq, hsu₂_sq]
    ring

lemma isAtkinLehnerCoset_disjoint {N d₁ d₂ : ℕ} {g : GL (Fin 2) ℝ}
    (hg₁ : IsAtkinLehnerCoset N d₁ g) (hg₂ : IsAtkinLehnerCoset N d₂ g) :
    d₁ = d₂ := by
  have h1 : IsAtkinLehnerCoset N (symmDiv d₁ d₂) 1 := by
    rw [← mul_inv_cancel g]
    exact isAtkinLehnerCoset_mul hg₁ (isAtkinLehnerCoset_inv hg₂)
  rcases h1 with ⟨hd₃_pos, _, α, _, _, _, _, heq⟩
  have h00 : (1 : ℝ) = (α : ℝ) * Real.sqrt (symmDiv d₁ d₂ : ℝ) := by
    have := congr_arg (fun x : GL (Fin 2) ℝ => (x : Matrix (Fin 2) (Fin 2) ℝ) 0 0) heq
    simpa using this
  have hsq : (1 : ℝ) = (α : ℝ) ^ 2 * (symmDiv d₁ d₂ : ℝ) := by
    calc (1 : ℝ) = ((α : ℝ) * Real.sqrt (symmDiv d₁ d₂ : ℝ)) ^ 2 := by rw [← h00]; ring
      _ = (α : ℝ) ^ 2 * (Real.sqrt (symmDiv d₁ d₂ : ℝ) * Real.sqrt (symmDiv d₁ d₂ : ℝ)) := by ring
      _ = (α : ℝ) ^ 2 * (symmDiv d₁ d₂ : ℝ) := by
          rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have hsqZ : (1 : ℤ) = α ^ 2 * (symmDiv d₁ d₂ : ℤ) := by exact_mod_cast hsq
  have hd₃_one : symmDiv d₁ d₂ = 1 := by
    have hdvd : (symmDiv d₁ d₂ : ℤ) ∣ 1 := ⟨α ^ 2, by linarith⟩
    have hdvdN : symmDiv d₁ d₂ ∣ 1 := Int.ofNat_dvd.mp hdvd
    exact Nat.eq_one_of_dvd_one hdvdN
  dsimp [symmDiv] at hd₃_one
  have hu₁ : d₁ / Nat.gcd d₁ d₂ = 1 := Nat.eq_one_of_mul_eq_one_right hd₃_one
  have hu₂ : d₂ / Nat.gcd d₁ d₂ = 1 := Nat.eq_one_of_mul_eq_one_left hd₃_one
  have heq₁ : d₁ = Nat.gcd d₁ d₂ := by
    have := Nat.div_mul_cancel (Nat.gcd_dvd_left d₁ d₂)
    rw [hu₁, one_mul] at this; exact this.symm
  have heq₂ : d₂ = Nat.gcd d₁ d₂ := by
    have := Nat.div_mul_cancel (Nat.gcd_dvd_right d₁ d₂)
    rw [hu₂, one_mul] at this; exact this.symm
  exact heq₁.trans heq₂.symm

/-- The Atkin–Lehner normalizer extension subgroup `G̃_N ≤ GL(2, ℝ)` for a positive level `N`.
Because `IsAtkinLehnerCoset N d` requires `(d : ℤ) * α * δ - (N / d) * β * γ = 1`, a coset
for `d ∣ N` is non-empty if and only if `gcd(d, N / d) = 1` (`d` is a Hall divisor of `N`);
when `N` is squarefree, every divisor `d ∣ N` is a Hall divisor, so `atkinLehnerGroup N hN`
is the full `2^{ω(N)}`-coset Atkin–Lehner extension `⊔_{d ∣ N} Γ₀(N) w_d^{(N)}`. -/
def atkinLehnerGroup (N : ℕ) (_hN : 0 < N) : Subgroup (GL (Fin 2) ℝ) where
  carrier := {g | ∃ d : ℕ, d ∣ N ∧ IsAtkinLehnerCoset N d g}
  one_mem' := by
    refine ⟨1, one_dvd N, ?_⟩
    rw [isAtkinLehnerCoset_one_iff]
    exact Subgroup.one_mem _
  mul_mem' := by
    rintro g₁ g₂ ⟨d₁, hd₁, hg₁⟩ ⟨d₂, hd₂, hg₂⟩
    refine ⟨symmDiv d₁ d₂, ?_, isAtkinLehnerCoset_mul hg₁ hg₂⟩
    exact dvd_trans (dvd_mul_left _ (Nat.gcd d₁ d₂)) (symmDiv_dvd hd₁ hd₂)
  inv_mem' := by
    rintro g ⟨d, hd, hg⟩
    exact ⟨d, hd, isAtkinLehnerCoset_inv hg⟩

lemma mem_atkinLehnerGroup_iff {N : ℕ} {hN : 0 < N} {g : GL (Fin 2) ℝ} :
    g ∈ atkinLehnerGroup N hN ↔ ∃ d : ℕ, d ∣ N ∧ IsAtkinLehnerCoset N d g :=
  Iff.rfl

lemma gamma0_le_atkinLehnerGroup (N : ℕ) (hN : 0 < N) :
    (Gamma0 N).map (mapGL ℝ) ≤ atkinLehnerGroup N hN := by
  intro g hg
  rw [mem_atkinLehnerGroup_iff]
  exact ⟨1, one_dvd N, (isAtkinLehnerCoset_one_iff N g).mpr hg⟩

lemma atkinLehnerGroup_det_eq_one {N : ℕ} {hN : 0 < N} {g : GL (Fin 2) ℝ}
    (hg : g ∈ atkinLehnerGroup N hN) : g.det.val = 1 := by
  rw [mem_atkinLehnerGroup_iff] at hg
  rcases hg with ⟨d, _, hd_pos, _, α, β, γ, δ, hdet, rfl⟩
  exact mkAtkinLehnerGL_det N d hd_pos α β γ δ hdet

/-- **Square-into-`Γ₀(N)` Law ([Atkin–Lehner 1970, Lemma 11 & §2])**:
every element of the determinant-one Atkin–Lehner normalizer group squares into
`(Gamma0 N).map (mapGL ℝ)`. -/
theorem atkinLehnerGroup_sq_mem_gamma0 {N : ℕ} {hN : 0 < N} {g : GL (Fin 2) ℝ}
    (hg : g ∈ atkinLehnerGroup N hN) :
    g ^ 2 ∈ (Gamma0 N).map (mapGL ℝ) := by
  rw [sq, ← isAtkinLehnerCoset_one_iff]
  rcases mem_atkinLehnerGroup_iff.mp hg with ⟨d, hd, hcos⟩
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hN
  simpa [symmDiv_self hd_pos] using isAtkinLehnerCoset_mul hcos hcos

/-- Conjugating an element of `(Gamma0 N).map (mapGL ℝ)` by any element of
`atkinLehnerGroup N hN` remains in `(Gamma0 N).map (mapGL ℝ)`. -/
theorem atkinLehnerGroup_conj_mem_gamma0 {N : ℕ} {hN : 0 < N} {g h : GL (Fin 2) ℝ}
    (hg : g ∈ atkinLehnerGroup N hN) (hh : h ∈ (Gamma0 N).map (mapGL ℝ)) :
    g * h * g⁻¹ ∈ (Gamma0 N).map (mapGL ℝ) := by
  rw [← isAtkinLehnerCoset_one_iff] at hh ⊢
  rcases mem_atkinLehnerGroup_iff.mp hg with ⟨d, hd, hcos⟩
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hN
  have hgh : IsAtkinLehnerCoset N d (g * h) := by
    simpa [symmDiv_one_right] using isAtkinLehnerCoset_mul hcos hh
  simpa [symmDiv_self hd_pos] using isAtkinLehnerCoset_mul hgh (isAtkinLehnerCoset_inv hcos)

/-- **Normality of `Γ₀(N)` in the Atkin–Lehner Group ([Atkin–Lehner 1970, Lemma 11 & §2])**:
`(Gamma0 N).map (mapGL ℝ)` is a normal subgroup of `atkinLehnerGroup N hN`. -/
theorem gamma0_normal_in_atkinLehnerGroup (N : ℕ) (hN : 0 < N) :
    (((Gamma0 N).map (mapGL ℝ)).subgroupOf (atkinLehnerGroup N hN)).Normal where
  conj_mem n hn g := by
    change (g : GL (Fin 2) ℝ) * (n : GL (Fin 2) ℝ) * (g : GL (Fin 2) ℝ)⁻¹ ∈
      (Gamma0 N).map (mapGL ℝ)
    exact atkinLehnerGroup_conj_mem_gamma0 g.2 hn

/-- Every commutator of elements of `atkinLehnerGroup N hN` lies in `(Gamma0 N).map (mapGL ℝ)`
(so the quotient `atkinLehnerGroup N hN / Γ₀(N)` is an elementary abelian 2-group). -/
theorem atkinLehnerGroup_comm_mem_gamma0 {N : ℕ} {hN : 0 < N} {g₁ g₂ : GL (Fin 2) ℝ}
    (hg₁ : g₁ ∈ atkinLehnerGroup N hN) (hg₂ : g₂ ∈ atkinLehnerGroup N hN) :
    g₁ * g₂ * g₁⁻¹ * g₂⁻¹ ∈ (Gamma0 N).map (mapGL ℝ) := by
  rw [mul_assoc (g₁ * g₂), ← isAtkinLehnerCoset_one_iff]
  rcases mem_atkinLehnerGroup_iff.mp hg₁ with ⟨d₁, hd₁, hcos₁⟩
  rcases mem_atkinLehnerGroup_iff.mp hg₂ with ⟨d₂, hd₂, hcos₂⟩
  have hd₁₂_pos : 0 < symmDiv d₁ d₂ :=
    symmDiv_pos (Nat.pos_of_dvd_of_pos hd₁ hN) (Nat.pos_of_dvd_of_pos hd₂ hN)
  have h12 : IsAtkinLehnerCoset N (symmDiv d₁ d₂) (g₁ * g₂) :=
    isAtkinLehnerCoset_mul hcos₁ hcos₂
  have h12_inv : IsAtkinLehnerCoset N (symmDiv d₁ d₂) (g₁⁻¹ * g₂⁻¹) :=
    isAtkinLehnerCoset_mul (isAtkinLehnerCoset_inv hcos₁) (isAtkinLehnerCoset_inv hcos₂)
  simpa [symmDiv_self hd₁₂_pos] using isAtkinLehnerCoset_mul h12 h12_inv

/-- Canonical Atkin–Lehner involution `w_d^{(N)} ∈ G̃_N` for `d ∣ N` when `N` is squarefree. -/
def canonicalAtkinLehner (N : ℕ) (hN : 0 < N) (hsf : Squarefree N)
    (d : ℕ) (hd : d ∣ N) : GL (Fin 2) ℝ :=
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hN
  have hcop : Nat.Coprime d (N / d) := by
    have hsf' : Squarefree (d * (N / d)) := by rwa [Nat.mul_div_cancel' hd]
    exact (Nat.squarefree_mul_iff.mp hsf').1
  let α : ℤ := Nat.gcdA d (N / d)
  let β : ℤ := -Nat.gcdB d (N / d)
  have hdet : (d : ℤ) * α * 1 - ((N / d : ℕ) : ℤ) * β * 1 = 1 := by
    have hbez := Nat.gcd_eq_gcd_ab d (N / d)
    rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
    dsimp only [α, β]
    linarith
  mkAtkinLehnerGL N d hd_pos α β 1 1 hdet

lemma canonicalAtkinLehner_mem_coset (N : ℕ) (hN : 0 < N) (hsf : Squarefree N)
    (d : ℕ) (hd : d ∣ N) :
    IsAtkinLehnerCoset N d (canonicalAtkinLehner N hN hsf d hd) := by
  dsimp [canonicalAtkinLehner]
  exact ⟨Nat.pos_of_dvd_of_pos hd hN, hd, _, _, 1, 1, _, rfl⟩

lemma canonicalAtkinLehner_mem_group (N : ℕ) (hN : 0 < N) (hsf : Squarefree N)
    (d : ℕ) (hd : d ∣ N) :
    canonicalAtkinLehner N hN hsf d hd ∈ atkinLehnerGroup N hN := by
  rw [mem_atkinLehnerGroup_iff]
  exact ⟨d, hd, canonicalAtkinLehner_mem_coset N hN hsf d hd⟩

/-- Multiplicative Atkin–Lehner sign extension `η_ext(d) = ∏_{p ∈ d.primeFactors} η(p)` from prime
signs `η : ℕ → ℂ` taking values in `{1, -1}` on prime divisors of `N`. -/
def extendSign (η : ℕ → ℂ) (d : ℕ) : ℂ :=
  ∏ p ∈ d.primeFactors, η p

@[simp]
lemma extendSign_one (η : ℕ → ℂ) : extendSign η 1 = 1 := by
  simp [extendSign]

lemma extendSign_prime {η : ℕ → ℂ} {p : ℕ} (hp : p.Prime) :
    extendSign η p = η p := by
  simp [extendSign, hp.primeFactors]

lemma extendSign_sq_eq_one {N : ℕ} {η : ℕ → ℂ}
    (hη : ∀ p, p.Prime → p ∣ N → η p = 1 ∨ η p = -1)
    {d : ℕ} (hd : d ∣ N) (_hN : 0 < N) :
    extendSign η d * extendSign η d = 1 := by
  unfold extendSign
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun p hp => ?_
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ N := dvd_trans (Nat.dvd_of_mem_primeFactors hp) hd
  rcases hη p hp_prime hp_dvd with h1 | hm1
  · simp [h1]
  · simp [hm1]

lemma extendSign_ne_zero {N : ℕ} {η : ℕ → ℂ}
    (hη : ∀ p, p.Prime → p ∣ N → η p = 1 ∨ η p = -1)
    {d : ℕ} (hd : d ∣ N) (hN : 0 < N) :
    extendSign η d ≠ 0 := by
  intro hz
  have := extendSign_sq_eq_one hη hd hN
  rw [hz, zero_mul] at this
  exact zero_ne_one this

lemma extendSign_coprime_mul (η : ℕ → ℂ) {a b : ℕ} (hcop : Nat.Coprime a b) :
    extendSign η (a * b) = extendSign η a * extendSign η b := by
  unfold extendSign
  rw [hcop.primeFactors_mul, Finset.prod_union hcop.disjoint_primeFactors]

lemma extendSign_symmDiv {N : ℕ} (hN : 0 < N) (hsf : Squarefree N)
    {η : ℕ → ℂ} (hη : ∀ p, p.Prime → p ∣ N → η p = 1 ∨ η p = -1)
    {d₁ d₂ : ℕ} (hd₁ : d₁ ∣ N) (hd₂ : d₂ ∣ N) :
    extendSign η (symmDiv d₁ d₂) = extendSign η d₁ * extendSign η d₂ := by
  let m := Nat.gcd d₁ d₂
  let u₁ := d₁ / m
  let u₂ := d₂ / m
  have hd₁_pos : 0 < d₁ := Nat.pos_of_dvd_of_pos hd₁ hN
  have hm_pos : 0 < m := Nat.gcd_pos_of_pos_left d₂ hd₁_pos
  have hm_dvd : m ∣ N := dvd_trans (Nat.gcd_dvd_left d₁ d₂) hd₁
  have hd₁_eq : d₁ = m * u₁ := (Nat.mul_div_cancel' (Nat.gcd_dvd_left d₁ d₂)).symm
  have hd₂_eq : d₂ = m * u₂ := (Nat.mul_div_cancel' (Nat.gcd_dvd_right d₁ d₂)).symm
  have hsf₁ : Squarefree d₁ := hsf.squarefree_of_dvd hd₁
  have hsf₂ : Squarefree d₂ := hsf.squarefree_of_dvd hd₂
  have hcop_mu₁ : Nat.Coprime m u₁ := (Nat.squarefree_mul_iff.mp (hd₁_eq ▸ hsf₁)).1
  have hcop_mu₂ : Nat.Coprime m u₂ := (Nat.squarefree_mul_iff.mp (hd₂_eq ▸ hsf₂)).1
  have hcop_u₁u₂ : Nat.Coprime u₁ u₂ := Nat.coprime_div_gcd_div_gcd hm_pos
  change extendSign η (u₁ * u₂) = extendSign η d₁ * extendSign η d₂
  rw [extendSign_coprime_mul η hcop_u₁u₂,
    hd₁_eq, extendSign_coprime_mul η hcop_mu₁,
    hd₂_eq, extendSign_coprime_mul η hcop_mu₂]
  have hmsq : extendSign η m * extendSign η m = 1 := extendSign_sq_eq_one hη hm_dvd hN
  calc extendSign η u₁ * extendSign η u₂
    _ = (extendSign η m * extendSign η m) * (extendSign η u₁ * extendSign η u₂) := by
        rw [hmsq, one_mul]
    _ = (extendSign η m * extendSign η u₁) * (extendSign η m * extendSign η u₂) := by ring

/-- Unique coset divisor `d ∣ N` of an element `g ∈ atkinLehnerGroup N hN`. -/
def cosetDivisor {N : ℕ} {hN : 0 < N} (g : atkinLehnerGroup N hN) : ℕ :=
  Classical.choose (mem_atkinLehnerGroup_iff.mp g.2)

lemma cosetDivisor_dvd {N : ℕ} {hN : 0 < N} (g : atkinLehnerGroup N hN) :
    cosetDivisor g ∣ N :=
  (Classical.choose_spec (mem_atkinLehnerGroup_iff.mp g.2)).1

lemma cosetDivisor_spec {N : ℕ} {hN : 0 < N} (g : atkinLehnerGroup N hN) :
    IsAtkinLehnerCoset N (cosetDivisor g) g.1 :=
  (Classical.choose_spec (mem_atkinLehnerGroup_iff.mp g.2)).2

lemma cosetDivisor_eq_of_mem {N : ℕ} {hN : 0 < N} (g : atkinLehnerGroup N hN)
    {d : ℕ} (hg : IsAtkinLehnerCoset N d g.1) :
    cosetDivisor g = d :=
  isAtkinLehnerCoset_disjoint (cosetDivisor_spec g) hg

/-- The Atkin–Lehner sign character `ρ_η : G̃_N →* ℂˣ` mapping `Γ₀(N) w_d ↦ η(d)`. -/
def atkinLehnerSignHom (N : ℕ) (hN : 0 < N) (hsf : Squarefree N)
    (η : ℕ → ℂ) (hη : ∀ p, p.Prime → p ∣ N → η p = 1 ∨ η p = -1) :
    atkinLehnerGroup N hN →* ℂˣ where
  toFun g := Units.mk0 (extendSign η (cosetDivisor g))
    (extendSign_ne_zero hη (cosetDivisor_dvd g) hN)
  map_one' := by
    ext
    have h1 : cosetDivisor (1 : atkinLehnerGroup N hN) = 1 := by
      apply cosetDivisor_eq_of_mem
      rw [isAtkinLehnerCoset_one_iff]
      exact Subgroup.one_mem _
    simp [h1]
  map_mul' g₁ g₂ := by
    ext
    have hmul : cosetDivisor (g₁ * g₂) = symmDiv (cosetDivisor g₁) (cosetDivisor g₂) :=
      cosetDivisor_eq_of_mem (g₁ * g₂)
        (isAtkinLehnerCoset_mul (cosetDivisor_spec g₁) (cosetDivisor_spec g₂))
    simp only [Units.val_mul, Units.val_mk0, hmul]
    exact extendSign_symmDiv hN hsf hη (cosetDivisor_dvd g₁) (cosetDivisor_dvd g₂)

/-- **Transitivity of `atkinLehnerGroup N hN` on Cusps**:
for any squarefree `N > 0` and any `γ₀ ∈ SL(2, ℤ)` (representing any cusp `mapGL ℝ γ₀ • ∞`
of `Γ₀(N)`), there exists `g ∈ atkinLehnerGroup N hN` with
`g • (∞ : OnePoint ℝ) = mapGL ℝ γ₀ • ∞`. -/
theorem exists_atkinLehnerGroup_smul_infty_eq (N : ℕ) (hN : 0 < N) (hsf : Squarefree N)
    (γ₀ : SL(2, ℤ)) :
    ∃ g ∈ atkinLehnerGroup N hN,
      g • (∞ : OnePoint ℝ) = (mapGL ℝ γ₀) • (∞ : OnePoint ℝ) := by
  let a : ℤ := γ₀.1 0 0
  let c : ℤ := γ₀.1 1 0
  rcases eq_or_ne c 0 with hc0 | hc_ne
  · refine ⟨1, Subgroup.one_mem _, ?_⟩
    rw [one_smul]
    have h10 : (mapGL ℝ γ₀ : GL (Fin 2) ℝ) 1 0 = 0 := by
      change (γ₀.1 1 0 : ℝ) = 0
      simp [c, hc0]
    exact (OnePoint.smul_infty_eq_self_iff.mpr h10).symm
  · let N₂ : ℕ := Nat.gcd N c.natAbs
    let N₁ : ℕ := N / N₂
    have hN₂_pos : 0 < N₂ := Nat.gcd_pos_of_pos_left _ hN
    have hN₁_pos : 0 < N₁ := Nat.div_pos (Nat.le_of_dvd hN (Nat.gcd_dvd_left N _)) hN₂_pos
    have hN₁_dvd : N₁ ∣ N := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left N _)
    have hN_div_N₁ : N / N₁ = N₂ := by
      have hmul : N₁ * N₂ = N := Nat.div_mul_cancel (Nat.gcd_dvd_left N _)
      rw [← hmul, Nat.mul_div_right _ hN₁_pos]
    have hN₂_dvd_c : (N₂ : ℤ) ∣ c := Int.natCast_dvd.mpr (Nat.gcd_dvd_right N c.natAbs)
    obtain ⟨c₁, hc₁⟩ := hN₂_dvd_c
    have hcop_ac : IsCoprime a c := by
      refine ⟨γ₀.1 1 1, -γ₀.1 0 1, ?_⟩
      have hdet := γ₀.2
      rw [Matrix.det_fin_two] at hdet
      dsimp [a, c]
      linarith
    have hcop_N₁c : IsCoprime (N₁ : ℤ) c := by
      have hmul : N₁ * N₂ = N := Nat.div_mul_cancel (Nat.gcd_dvd_left N _)
      have hsf' : Squarefree (N₁ * N₂) := by rwa [hmul]
      have hcop1 : Nat.Coprime N₁ N₂ := (Nat.squarefree_mul_iff.mp hsf').1
      have hcop2 : Nat.Coprime N₁ (c.natAbs / N₂) :=
        Nat.coprime_div_gcd_div_gcd hN₂_pos
      have hc_abs : c.natAbs = N₂ * (c.natAbs / N₂) :=
        (Nat.mul_div_cancel' (Nat.gcd_dvd_right N c.natAbs)).symm
      have hcop_nat : Nat.Coprime N₁ c.natAbs := by
        rw [hc_abs]; exact hcop1.mul_right hcop2
      have hcopZ : IsCoprime (N₁ : ℤ) (c.natAbs : ℤ) := hcop_nat.isCoprime
      rcases Int.natAbs_eq c with hce | hce
      · rwa [hce]
      · rw [hce]; exact hcopZ.neg_right
    have hcop_prod : IsCoprime ((N₁ : ℤ) * a) c := hcop_N₁c.mul_left hcop_ac
    obtain ⟨δ, β_neg, hbez⟩ := hcop_prod
    let β : ℤ := -β_neg
    have hdet : (N₁ : ℤ) * a * δ - ((N / N₁ : ℕ) : ℤ) * β * c₁ = 1 := by
      rw [hN_div_N₁]
      dsimp [β]
      have hcc : (N₂ : ℤ) * (-β_neg) * c₁ = -(((N₂ : ℤ) * c₁) * β_neg) := by ring
      rw [hcc, ← hc₁]
      linarith
    let g := mkAtkinLehnerGL N N₁ hN₁_pos a β c₁ δ hdet
    have hg_mem : g ∈ atkinLehnerGroup N hN := by
      rw [mem_atkinLehnerGroup_iff]
      exact ⟨N₁, hN₁_dvd, hN₁_pos, hN₁_dvd, a, β, c₁, δ, hdet, rfl⟩
    refine ⟨g, hg_mem, ?_⟩
    have hs_ne : Real.sqrt (N₁ : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by exact_mod_cast hN₁_pos)
    have hcR_ne : (c : ℝ) ≠ 0 := by exact_mod_cast hc_ne
    have hg10 : (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = (c : ℝ) * Real.sqrt (N₁ : ℝ) := by
      dsimp only [g]
      rw [mkAtkinLehnerGL_apply_10, hN_div_N₁]
      have hcR : (c : ℝ) = (N₂ : ℝ) * (c₁ : ℝ) := by exact_mod_cast hc₁
      rw [hcR]
    have hg00 : (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = (a : ℝ) * Real.sqrt (N₁ : ℝ) := rfl
    have hγ10 : (mapGL ℝ γ₀ : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = (c : ℝ) := rfl
    have hγ00 : (mapGL ℝ γ₀ : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = (a : ℝ) := rfl
    rw [OnePoint.smul_infty_eq_ite, OnePoint.smul_infty_eq_ite]
    simp [hg10, hg00, hγ10, hγ00, hcR_ne, hs_ne, mul_div_mul_right]

end TruthMines.Core.NumberTheory.Automorphic.AtkinLehner
