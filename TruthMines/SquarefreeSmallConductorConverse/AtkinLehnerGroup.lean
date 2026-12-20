/-
Copyright (c) 2026 Truth Mines Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.NumberTheory.ModularForms.Cusps
public import TruthMines.SquarefreeSmallConductorConverse.HeightGeneration

/-!
# The Full Atkin–Lehner Group for Squarefree Levels and Small-Denominator Generation

For any positive squarefree integer `N`, we construct the full `2^{ω(N)}`-coset Atkin–Lehner
extension `atkinLehnerGroup N ≤ GL(2, ℝ)` of `(Gamma0 N).map (mapGL ℝ)` via the intrinsic coset
parametrization `IsAtkinLehnerCoset N d g` (`d ∣ N`):

`g = (1 / √d) !![d * α, β; N * γ, d * δ]` with `α, β, γ, δ ∈ ℤ` and `d * α * δ - (N / d) * β * γ = 1`.

We prove:
1. Multiplication law `IsAtkinLehnerCoset N d₁ g₁ → IsAtkinLehnerCoset N d₂ g₂ →
   IsAtkinLehnerCoset N ((d₁ * d₂) / gcd(d₁, d₂)^2) (g₁ * g₂)` and coset disjointness;
2. Well-definedness of the Atkin–Lehner sign character `atkinLehnerSignHom` on `atkinLehnerGroup N`;
3. Full generation of the Atkin–Lehner extension `atkinLehnerGroup N` by `-I`, `T₁`, and the
   small-denominator matrices `smallDenomElem N hN q hq1 a b` for `1 ≤ q ≤ Nat.sqrt N` (whose
   `q = 1` instance is the Fricke involution `w_N` in the divisor-`N` coset `Γ₀(N) w_N`, disjoint
   from `Γ₀(N)` when `N > 1`) via `height_generation`, so that every element of its
   index-`2^{ω(N)}` subgroup `(Gamma0 N).map (mapGL ℝ)` is expressed as a word in these generators
   of the extension;
4. Transitive action of `atkinLehnerGroup N` on `ℙ¹(ℚ)` (sending `∞` to every cusp of `Γ₀(N)`).
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup Set OnePoint
open scoped MatrixGroups

namespace TruthMines.SquarefreeSmallConductorConverse

/-- Determinant-one Fricke involution `w_M = !![0, -1/√M; √M, 0]` in `GL (Fin 2) ℝ` for `M > 0`. -/
def frickeGL (M : ℕ) (hM : 0 < M) : GL (Fin 2) ℝ :=
  let s : ℝ := Real.sqrt (M : ℝ)
  have hs : s ≠ 0 := Real.sqrt_ne_zero'.mpr (by exact_mod_cast hM)
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, -s⁻¹; s, 0] (by
    simp [Matrix.det_fin_two, hs])

@[simp]
lemma frickeGL_det (M : ℕ) (hM : 0 < M) : (frickeGL M hM).det.val = 1 := by
  have hs : Real.sqrt (M : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by exact_mod_cast hM)
  simp [frickeGL, Matrix.det_fin_two, hs]

@[simp]
lemma frickeGL_apply_00 (M : ℕ) (hM : 0 < M) :
    (frickeGL M hM : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 0 := rfl
@[simp]
lemma frickeGL_apply_01 (M : ℕ) (hM : 0 < M) :
    (frickeGL M hM : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = -(Real.sqrt (M : ℝ))⁻¹ := rfl
@[simp]
lemma frickeGL_apply_10 (M : ℕ) (hM : 0 < M) :
    (frickeGL M hM : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = Real.sqrt (M : ℝ) := rfl
@[simp]
lemma frickeGL_apply_11 (M : ℕ) (hM : 0 < M) :
    (frickeGL M hM : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 0 := rfl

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

/-- Small-denominator Atkin–Lehner matrix `p_{q, a, b} = T_{a/q} w_{N₁ q²} T_{-b/q}` for
`N₂ = gcd(N, q)`, `N₁ = N / N₂`, and `N₁ a b ≡ -1 (mod q)`. -/
def smallDenomElem (N : ℕ) (hN : 0 < N) (q : ℕ) (hq : 0 < q) (a b : ℤ) : GL (Fin 2) ℝ :=
  let N₁ : ℕ := N / Nat.gcd N q
  have hN₁_pos : 0 < N₁ :=
    Nat.div_pos (Nat.le_of_dvd hN (Nat.gcd_dvd_left N q)) (Nat.gcd_pos_of_pos_left q hN)
  have hM_pos : 0 < N₁ * (q * q) := Nat.mul_pos hN₁_pos (Nat.mul_pos hq hq)
  transGL ((a : ℝ) / (q : ℝ)) * frickeGL (N₁ * (q * q)) hM_pos * transGL (-(b : ℝ) / (q : ℝ))

lemma smallDenomElem_mem_coset (N : ℕ) (hN : 0 < N)
    (q : ℕ) (hq : 0 < q) (a b : ℤ)
    (hcong : (q : ℤ) ∣ (-1 - ((N / Nat.gcd N q : ℕ) : ℤ) * a * b)) :
    IsAtkinLehnerCoset N (N / Nat.gcd N q) (smallDenomElem N hN q hq a b) := by
  let N₂ : ℕ := Nat.gcd N q
  let N₁ : ℕ := N / N₂
  have hN₂_pos : 0 < N₂ := Nat.gcd_pos_of_pos_left q hN
  have hN₂_dvd_N : N₂ ∣ N := Nat.gcd_dvd_left N q
  have hN₂_dvd_q : N₂ ∣ q := Nat.gcd_dvd_right N q
  have hN₁_pos : 0 < N₁ := Nat.div_pos (Nat.le_of_dvd hN hN₂_dvd_N) hN₂_pos
  have hN₁_dvd_N : N₁ ∣ N := Nat.div_dvd_of_dvd hN₂_dvd_N
  have hN_div_N₁ : N / N₁ = N₂ := by
    have hmul : N₁ * N₂ = N := Nat.div_mul_cancel hN₂_dvd_N
    rw [← hmul, Nat.mul_div_right _ hN₁_pos]
  obtain ⟨k, hk⟩ := hcong
  let q₁ : ℕ := q / N₂
  have hq_eq : q = N₂ * q₁ := (Nat.mul_div_cancel' hN₂_dvd_q).symm
  have hdet : (N₁ : ℤ) * a * (-b) - ((N / N₁ : ℕ) : ℤ) * k * (q₁ : ℤ) = 1 := by
    rw [hN_div_N₁]
    have hqk : (N₂ : ℤ) * k * (q₁ : ℤ) = (q : ℤ) * k := by
      have hqZ : (q : ℤ) = (N₂ : ℤ) * (q₁ : ℤ) := by exact_mod_cast hq_eq
      rw [hqZ]; ring
    rw [hqk, ← hk]
    ring
  refine ⟨hN₁_pos, hN₁_dvd_N, a, k, (q₁ : ℤ), -b, hdet, ?_⟩
  have hqR_ne : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hsN₁_pos : 0 < (N₁ : ℝ) := by exact_mod_cast hN₁_pos
  have hsN₁_ne : Real.sqrt (N₁ : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hsN₁_pos
  have hsM : Real.sqrt ((N₁ * (q * q) : ℕ) : ℝ) = Real.sqrt (N₁ : ℝ) * (q : ℝ) := by
    push_cast
    rw [Real.sqrt_mul hsN₁_pos.le, ← sq, Real.sqrt_sq (Nat.cast_nonneg q)]
  have hkR : (k : ℝ) = (-1 - (N₁ : ℝ) * (a : ℝ) * (b : ℝ)) / (q : ℝ) := by
    have hkZ : ((-1 - (N₁ : ℤ) * a * b : ℤ) : ℝ) = ((q : ℤ) * k : ℤ) := by exact_mod_cast hk
    push_cast at hkZ
    rw [hkZ, mul_div_cancel_left₀ _ hqR_ne]
  have hq₁R : ((N / N₁ : ℕ) : ℝ) * ((q₁ : ℤ) : ℝ) = (q : ℝ) := by
    rw [hN_div_N₁]
    exact_mod_cast hq_eq.symm
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, smallDenomElem, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.isValue, transGL_apply_00, transGL_apply_01, transGL_apply_10,
      frickeGL_apply_00, frickeGL_apply_10, mkAtkinLehnerGL_apply_00]
    dsimp only [N₁, N₂] at hsM hsN₁_ne ⊢
    rw [hsM]
    field_simp [hqR_ne, hsN₁_ne]
    ring
  · simp only [Fin.zero_eta, Fin.mk_one, smallDenomElem, Units.val_mul, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.isValue, transGL_apply_00, transGL_apply_01, transGL_apply_11,
      frickeGL_apply_00, frickeGL_apply_01, frickeGL_apply_10, frickeGL_apply_11,
      mkAtkinLehnerGL_apply_01, hkR]
    dsimp only [N₁, N₂] at hsM hsN₁_pos hsN₁_ne ⊢
    rw [hsM]
    field_simp [hqR_ne, hsN₁_ne]
    ring_nf
    rw [Real.sq_sqrt hsN₁_pos.le]
    ring
  · simp only [Fin.zero_eta, Fin.mk_one, smallDenomElem, Units.val_mul, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.isValue, transGL_apply_00, transGL_apply_10, transGL_apply_11,
      frickeGL_apply_00, frickeGL_apply_10, mkAtkinLehnerGL_apply_10]
    dsimp only [N₁, N₂] at hsM hq₁R ⊢
    rw [hsM, ← hq₁R]
    ring
  · simp only [Fin.mk_one, smallDenomElem, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.isValue, transGL_apply_01, transGL_apply_10, transGL_apply_11,
      frickeGL_apply_00, frickeGL_apply_01, frickeGL_apply_10, frickeGL_apply_11,
      mkAtkinLehnerGL_apply_11, Int.cast_neg]
    dsimp only [N₁, N₂] at hsM ⊢
    rw [hsM]
    field_simp [hqR_ne]
    ring

@[simp]
lemma smallDenomElem_apply_10 (N : ℕ) (hN : 0 < N) (q : ℕ) (hq : 0 < q) (a b : ℤ) :
    (smallDenomElem N hN q hq a b : Matrix (Fin 2) (Fin 2) ℝ) 1 0 =
      (q : ℝ) * Real.sqrt ((N / Nat.gcd N q : ℕ) : ℝ) := by
  have hsN₁_nn : 0 ≤ ((N / Nat.gcd N q : ℕ) : ℝ) := Nat.cast_nonneg _
  have hsM : Real.sqrt (((N / Nat.gcd N q) * (q * q) : ℕ) : ℝ) =
      Real.sqrt ((N / Nat.gcd N q : ℕ) : ℝ) * (q : ℝ) := by
    push_cast
    rw [Real.sqrt_mul hsN₁_nn, ← sq, Real.sqrt_sq (Nat.cast_nonneg q)]
  simp only [smallDenomElem, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
    transGL_apply_10, transGL_apply_11, frickeGL_apply_00, frickeGL_apply_10,
    transGL_apply_00, hsM]
  ring

@[simp]
lemma smallDenomElem_apply_11 (N : ℕ) (hN : 0 < N) (q : ℕ) (hq : 0 < q) (a b : ℤ) :
    (smallDenomElem N hN q hq a b : Matrix (Fin 2) (Fin 2) ℝ) 1 1 =
      -(b : ℝ) * Real.sqrt ((N / Nat.gcd N q : ℕ) : ℝ) := by
  have hqR_ne : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hsN₁_nn : 0 ≤ ((N / Nat.gcd N q : ℕ) : ℝ) := Nat.cast_nonneg _
  have hsM : Real.sqrt (((N / Nat.gcd N q) * (q * q) : ℕ) : ℝ) =
      Real.sqrt ((N / Nat.gcd N q : ℕ) : ℝ) * (q : ℝ) := by
    push_cast
    rw [Real.sqrt_mul hsN₁_nn, ← sq, Real.sqrt_sq (Nat.cast_nonneg q)]
  simp only [smallDenomElem, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
    transGL_apply_10, transGL_apply_11, frickeGL_apply_01, frickeGL_apply_11,
    frickeGL_apply_00, frickeGL_apply_10, transGL_apply_01, hsM]
  field_simp [hqR_ne]
  ring

/-- Existence of a modular inverse `a` with `gcd(a, q) = 1` and `N₁ * a * b ≡ -1 (mod q)`
whenever `N` is squarefree and `gcd(b, q) = 1`. -/
lemma exists_coprime_unit_congr (N : ℕ) (hN : 0 < N) (hsf : Squarefree N)
    (q : ℕ) (hq : 1 ≤ q) (b : ℤ) (hbq : Nat.Coprime q b.natAbs) :
    ∃ a : ℤ, Nat.Coprime q a.natAbs ∧
      (q : ℤ) ∣ (-1 - ((N / Nat.gcd N q : ℕ) : ℤ) * a * b) := by
  let N₂ : ℕ := Nat.gcd N q
  let N₁ : ℕ := N / N₂
  have hcop_N₁q : Nat.Coprime N₁ q := by
    have hsf' : Squarefree (N₁ * N₂) := by rwa [Nat.div_mul_cancel (Nat.gcd_dvd_left N q)]
    have hcop_N₁N₂ : Nat.Coprime N₁ N₂ := (Nat.squarefree_mul_iff.mp hsf').1
    have hcop_N₁q₁ : Nat.Coprime N₁ (q / N₂) :=
      Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left q hN)
    have hq_eq : q = N₂ * (q / N₂) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right N q)).symm
    rw [hq_eq]
    exact hcop_N₁N₂.mul_right hcop_N₁q₁
  rcases eq_or_lt_of_le hq with rfl | hq2
  · exact ⟨1, by simp, one_dvd _⟩
  · have : NeZero q := ⟨by omega⟩
    have huN₁ : IsUnit (N₁ : ZMod q) := (ZMod.isUnit_iff_coprime N₁ q).mpr hcop_N₁q
    have hub : IsUnit (b : ZMod q) := by
      have hnat : IsUnit ((b.natAbs : ℕ) : ZMod q) :=
        (ZMod.isUnit_iff_coprime b.natAbs q).mpr hbq.symm
      rcases Int.natAbs_eq b with hb | hb
      · have hcast : (b : ZMod q) = ((b.natAbs : ℕ) : ZMod q) := by
          conv_lhs => rw [hb]
          simp
        rwa [hcast]
      · have hneg : (b : ZMod q) = -((b.natAbs : ℕ) : ZMod q) := by
          conv_lhs => rw [hb]
          simp
        rw [hneg]
        exact hnat.neg
    let u : (ZMod q)ˣ := -(huN₁.unit * hub.unit)⁻¹
    let a : ℤ := (u.val.val : ℤ)
    have ha_cop : Nat.Coprime q a.natAbs := by
      have hu_unit : IsUnit (u.val.val : ZMod q) := by
        simp
      have h1 : Nat.Coprime u.val.val q := (ZMod.isUnit_iff_coprime u.val.val q).mp hu_unit
      have ha_abs : a.natAbs = u.val.val := Int.natAbs_natCast u.val.val
      rw [ha_abs]
      exact h1.symm
    refine ⟨a, ha_cop, ?_⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have ha_cast : (a : ZMod q) = u.val := by
      dsimp [a]
      simp
    change ((-1 - (N₁ : ℤ) * a * b : ℤ) : ZMod q) = 0
    push_cast
    rw [ha_cast]
    have hmul_u : (N₁ : ZMod q) * (b : ZMod q) * u.val = -1 := by
      have hprod : ((huN₁.unit * hub.unit : (ZMod q)ˣ) : ZMod q) =
          (N₁ : ZMod q) * (b : ZMod q) := by simp
      have hu_val : u.val = -(((huN₁.unit * hub.unit)⁻¹ : (ZMod q)ˣ) : ZMod q) := rfl
      rw [hu_val, mul_neg, ← hprod, Units.mul_inv]
    calc (-1 : ZMod q) - (N₁ : ZMod q) * u.val * (b : ZMod q)
      _ = (-1 : ZMod q) - ((N₁ : ZMod q) * (b : ZMod q) * u.val) := by ring
      _ = (-1 : ZMod q) - (-1 : ZMod q) := by rw [hmul_u]
      _ = 0 := by ring

/-- Every element of `atkinLehnerGroup N hN` fixing `∞` (`g 1 0 = 0`) is `± T₁^n`. -/
lemma atkinLehnerGroup_stabilizer_infty {N : ℕ} {hN : 0 < N} {g : GL (Fin 2) ℝ}
    (hg : g ∈ atkinLehnerGroup N hN) (hc : g 1 0 = 0) :
    ∃ (n : ℤ), g = (transGL 1) ^ n ∨ g = -((transGL 1) ^ n) := by
  rw [mem_atkinLehnerGroup_iff] at hg
  rcases hg with ⟨d, _, hd_pos, hd_dvd, α, β, γ, δ, hdet, rfl⟩
  have h10 : ((N / d : ℕ) : ℝ) * (γ : ℝ) * Real.sqrt (d : ℝ) = 0 := hc
  have hNd_pos : 0 < N / d := Nat.div_pos (Nat.le_of_dvd hN hd_dvd) hd_pos
  have hs_ne : Real.sqrt (d : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by exact_mod_cast hd_pos)
  have hNd_ne : ((N / d : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hNd_pos.ne'
  have hγR : (γ : ℝ) = 0 := by
    have := mul_eq_zero.mp (mul_eq_zero.mp h10 |>.resolve_right hs_ne)
    exact this.resolve_left hNd_ne
  have hγ : γ = 0 := by exact_mod_cast hγR
  rw [hγ, mul_zero, sub_zero] at hdet
  have hd_dvd1 : (d : ℤ) ∣ 1 := ⟨α * δ, by linarith⟩
  have hd1 : d = 1 := Nat.eq_one_of_dvd_one (Int.ofNat_dvd.mp hd_dvd1)
  subst hd1
  simp only [Nat.cast_one, one_mul] at hdet
  have hα_unit : α = 1 ∨ α = -1 := Int.eq_one_or_neg_one_of_mul_eq_one hdet
  rcases hα_unit with rfl | rfl
  · have hδ : δ = 1 := by linarith
    subst hδ
    refine ⟨β, Or.inl ?_⟩
    rw [transGL_zpow]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hγ]
  · have hδ : δ = -1 := by linarith
    subst hδ
    refine ⟨-β, Or.inr ?_⟩
    rw [transGL_zpow]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hγ]

/-- Uniform lower-left gap `|g 1 0| ≥ 1` for all elements of `atkinLehnerGroup N hN` with
`g 1 0 ≠ 0`. -/
lemma atkinLehnerGroup_lowerLeft_gap {N : ℕ} {hN : 0 < N} {g : GL (Fin 2) ℝ}
    (hg : g ∈ atkinLehnerGroup N hN) (hc : g 1 0 ≠ 0) :
    (1 : ℝ) ≤ |g 1 0| := by
  rw [mem_atkinLehnerGroup_iff] at hg
  rcases hg with ⟨d, _, hd_pos, hd_dvd, α, β, γ, δ, hdet, rfl⟩
  have h10 : (mkAtkinLehnerGL N d hd_pos α β γ δ hdet : Matrix (Fin 2) (Fin 2) ℝ) 1 0 =
      ((N / d : ℕ) : ℝ) * (γ : ℝ) * Real.sqrt (d : ℝ) := rfl
  rw [h10] at hc ⊢
  have hNd_pos : 1 ≤ N / d := Nat.div_pos (Nat.le_of_dvd hN hd_dvd) hd_pos
  have hγ_ne : γ ≠ 0 := by
    intro h0; rw [h0] at hc; simp at hc
  have hγ_abs : (1 : ℝ) ≤ |(γ : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |γ| := Int.one_le_abs hγ_ne
    have h2 : (1 : ℝ) ≤ ((|γ| : ℤ) : ℝ) := by exact_mod_cast h1
    simpa [Int.cast_abs] using h2
  have hNd_ge : (1 : ℝ) ≤ ((N / d : ℕ) : ℝ) := by exact_mod_cast hNd_pos
  have hsd_ge : (1 : ℝ) ≤ Real.sqrt (d : ℝ) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast hd_pos)
  rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (N / d)),
    abs_of_nonneg (Real.sqrt_nonneg _)]
  calc (1 : ℝ) = 1 * 1 * 1 := by ring
    _ ≤ ((N / d : ℕ) : ℝ) * |(γ : ℝ)| * Real.sqrt (d : ℝ) := by
        gcongr

/-- Local finiteness of lower rows of `atkinLehnerGroup N hN`. -/
lemma atkinLehnerGroup_finite_lowerRows (N : ℕ) (hN : 0 < N) (z : ℍ) (B : ℝ) :
    (lowerRow '' {g : GL (Fin 2) ℝ |
      g ∈ atkinLehnerGroup N hN ∧ Complex.normSq (denom g z) ≤ B}).Finite := by
  let B₀ : ℝ := max B 0
  let C_γ : ℕ := ⌊Real.sqrt B₀ / z.im⌋₊ + 1
  let C_δ : ℕ := ⌊Real.sqrt B₀ + (N : ℝ) * (C_γ : ℝ) * |z.re| * Real.sqrt (N : ℝ)⌋₊ + 1
  let divs : Finset ℕ := Nat.divisors N
  let I_γ : Finset ℤ := Finset.Icc (-(C_γ : ℤ)) (C_γ : ℤ)
  let I_δ : Finset ℤ := Finset.Icc (-(C_δ : ℤ)) (C_δ : ℤ)
  let finRows : Finset (ℝ × ℝ) :=
    divs.biUnion fun d =>
      I_γ.biUnion fun γ =>
        I_δ.image fun δ : ℤ =>
          (((N / d : ℕ) : ℝ) * (γ : ℝ) * Real.sqrt (d : ℝ), (δ : ℝ) * Real.sqrt (d : ℝ))
  refine finRows.finite_toSet.subset ?_
  rintro _ ⟨g, ⟨hg_mem, hB⟩, rfl⟩
  rw [mem_atkinLehnerGroup_iff] at hg_mem
  rcases hg_mem with ⟨d, hd_dvd, hd_pos, _, α, β, γ, δ, hdet, rfl⟩
  have hB_le : Complex.normSq (denom (mkAtkinLehnerGL N d hd_pos α β γ δ hdet) z) ≤ B₀ :=
    hB.trans (le_max_left B 0)
  rw [normSq_denom_eq_lowerRow] at hB_le
  have h10 : (mkAtkinLehnerGL N d hd_pos α β γ δ hdet : Matrix (Fin 2) (Fin 2) ℝ) 1 0 =
      ((N / d : ℕ) : ℝ) * (γ : ℝ) * Real.sqrt (d : ℝ) := rfl
  have h11 : (mkAtkinLehnerGL N d hd_pos α β γ δ hdet : Matrix (Fin 2) (Fin 2) ℝ) 1 1 =
      (δ : ℝ) * Real.sqrt (d : ℝ) := rfl
  have hNd_ge : (1 : ℝ) ≤ ((N / d : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_pos (Nat.le_of_dvd hN hd_dvd) hd_pos)
  have hsd_ge : (1 : ℝ) ≤ Real.sqrt (d : ℝ) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast hd_pos)
  -- Bound `|γ|`
  have h_im_sq : (((N / d : ℕ) : ℝ) * (γ : ℝ) * Real.sqrt (d : ℝ) * z.im) ^ 2 ≤ B₀ := by
    rw [h10, h11] at hB_le
    nlinarith [sq_nonneg (((N / d : ℕ) : ℝ) * (γ : ℝ) * Real.sqrt (d : ℝ) * z.re +
      (δ : ℝ) * Real.sqrt (d : ℝ))]
  have h_im_abs : |((N / d : ℕ) : ℝ) * (γ : ℝ) * Real.sqrt (d : ℝ) * z.im| ≤ Real.sqrt B₀ := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt h_im_sq
  have hγ_abs : |(γ : ℝ)| ≤ Real.sqrt B₀ / z.im := by
    rw [le_div_iff₀ z.im_pos]
    calc |(γ : ℝ)| * z.im
      _ ≤ ((N / d : ℕ) : ℝ) * |(γ : ℝ)| * Real.sqrt (d : ℝ) * z.im := by
          have : 1 * |(γ : ℝ)| * 1 ≤ ((N / d : ℕ) : ℝ) * |(γ : ℝ)| * Real.sqrt (d : ℝ) := by
            gcongr
          nlinarith [z.im_pos]
      _ = |((N / d : ℕ) : ℝ) * (γ : ℝ) * Real.sqrt (d : ℝ) * z.im| := by
          have hNd_abs : |((N / d : ℕ) : ℝ)| = ((N / d : ℕ) : ℝ) :=
            abs_of_nonneg (Nat.cast_nonneg (N / d))
          have hsd_abs : |Real.sqrt (d : ℝ)| = Real.sqrt (d : ℝ) :=
            abs_of_nonneg (Real.sqrt_nonneg _)
          have hzim_abs : |z.im| = z.im := abs_of_pos z.im_pos
          symm
          rw [abs_mul, abs_mul, abs_mul, hNd_abs, hsd_abs, hzim_abs]
      _ ≤ Real.sqrt B₀ := h_im_abs
  have hγ_le_C : |(γ : ℝ)| ≤ (C_γ : ℝ) := by
    dsimp [C_γ]
    push_cast
    linarith [Nat.lt_floor_add_one (Real.sqrt B₀ / z.im)]
  have hγ_mem : γ ∈ I_γ := by
    rw [Finset.mem_Icc]
    have hbounds := abs_le.mp hγ_le_C
    constructor
    · exact Int.cast_le (R := ℝ).mp (by push_cast; exact hbounds.1)
    · exact Int.cast_le (R := ℝ).mp (by push_cast; exact hbounds.2)
  -- Bound `|δ|`
  have h_re_sq : (((N / d : ℕ) : ℝ) * (γ : ℝ) * Real.sqrt (d : ℝ) * z.re +
      (δ : ℝ) * Real.sqrt (d : ℝ)) ^ 2 ≤ B₀ := by
    rw [h10, h11] at hB_le
    nlinarith [sq_nonneg (((N / d : ℕ) : ℝ) * (γ : ℝ) * Real.sqrt (d : ℝ) * z.im)]
  have h_re_abs : |((N / d : ℕ) : ℝ) * (γ : ℝ) * Real.sqrt (d : ℝ) * z.re +
      (δ : ℝ) * Real.sqrt (d : ℝ)| ≤ Real.sqrt B₀ := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt h_re_sq
  have hNd_le_N : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.div_le_self N d
  have hsd_le_sN : Real.sqrt (d : ℝ) ≤ Real.sqrt (N : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_of_dvd hN hd_dvd)
  have hδ_abs : |(δ : ℝ)| ≤ Real.sqrt B₀ + (N : ℝ) * (C_γ : ℝ) * |z.re| * Real.sqrt (N : ℝ) := by
    have h1 : |(δ : ℝ)| * Real.sqrt (d : ℝ) = |(δ : ℝ) * Real.sqrt (d : ℝ)| := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have h2 : |(δ : ℝ) * Real.sqrt (d : ℝ)| ≤
        Real.sqrt B₀ + |((N / d : ℕ) : ℝ) * (γ : ℝ) * Real.sqrt (d : ℝ) * z.re| := by
      set u : ℝ := ((N / d : ℕ) : ℝ) * (γ : ℝ) * Real.sqrt (d : ℝ) * z.re
      set v : ℝ := (δ : ℝ) * Real.sqrt (d : ℝ)
      have htri := abs_add_le (u + v) (-u)
      have hadd : (u + v) + (-u) = v := by ring
      rw [hadd, abs_neg] at htri
      linarith
    have h3 : |((N / d : ℕ) : ℝ) * (γ : ℝ) * Real.sqrt (d : ℝ) * z.re| ≤
        (N : ℝ) * (C_γ : ℝ) * |z.re| * Real.sqrt (N : ℝ) := by
      have ha1 : |((N / d : ℕ) : ℝ) * (γ : ℝ) * Real.sqrt (d : ℝ) * z.re| =
          |((N / d : ℕ) : ℝ) * (γ : ℝ) * Real.sqrt (d : ℝ)| * |z.re| := abs_mul _ _
      have ha2 : |((N / d : ℕ) : ℝ) * (γ : ℝ) * Real.sqrt (d : ℝ)| =
          |((N / d : ℕ) : ℝ) * (γ : ℝ)| * |Real.sqrt (d : ℝ)| := abs_mul _ _
      have ha3 : |((N / d : ℕ) : ℝ) * (γ : ℝ)| =
          |((N / d : ℕ) : ℝ)| * |(γ : ℝ)| := abs_mul _ _
      rw [ha1, ha2, ha3, abs_of_nonneg (Nat.cast_nonneg (N / d)),
        abs_of_nonneg (Real.sqrt_nonneg _)]
      calc ((N / d : ℕ) : ℝ) * |(γ : ℝ)| * Real.sqrt (d : ℝ) * |z.re|
        _ = ((N / d : ℕ) : ℝ) * |(γ : ℝ)| * |z.re| * Real.sqrt (d : ℝ) := by ring
        _ ≤ (N : ℝ) * (C_γ : ℝ) * |z.re| * Real.sqrt (N : ℝ) := by gcongr
    have h4 : |(δ : ℝ)| ≤ |(δ : ℝ)| * Real.sqrt (d : ℝ) :=
      le_mul_of_one_le_right (abs_nonneg _) hsd_ge
    linarith
  have hδ_le_C : |(δ : ℝ)| ≤ (C_δ : ℝ) := by
    dsimp [C_δ]
    push_cast
    linarith [Nat.lt_floor_add_one (Real.sqrt B₀ + (N : ℝ) * (C_γ : ℝ) * |z.re| * Real.sqrt (N : ℝ))]
  have hδ_mem : δ ∈ I_δ := by
    rw [Finset.mem_Icc]
    have hbounds := abs_le.mp hδ_le_C
    constructor
    · exact Int.cast_le (R := ℝ).mp (by push_cast; exact hbounds.1)
    · exact Int.cast_le (R := ℝ).mp (by push_cast; exact hbounds.2)
  rw [Finset.mem_coe, Finset.mem_biUnion]
  refine ⟨d, Nat.mem_divisors.mpr ⟨hd_dvd, hN.ne'⟩, ?_⟩
  rw [Finset.mem_biUnion]
  refine ⟨γ, hγ_mem, ?_⟩
  rw [Finset.mem_image]
  exact ⟨δ, hδ_mem, by simp [lowerRow, h10, h11]⟩

/-- **Main Group-Generation Theorem for Squarefree Levels**:
If a subgroup `H ≤ atkinLehnerGroup N hN` contains `-1`, `T₁`, and `smallDenomElem N hN q hq a b`
for every `1 ≤ q ≤ Nat.sqrt N` and `a, b ∈ ℤ` with `gcd(a, q) = gcd(b, q) = 1` and
`q ∣ (-1 - (N / gcd(N, q)) * a * b)`, then `H = atkinLehnerGroup N hN`. -/
theorem atkinLehnerGroup_eq_of_small_denominators
    (N : ℕ) (hN : 0 < N) (hsf : Squarefree N)
    {H : Subgroup (GL (Fin 2) ℝ)}
    (hHG : H ≤ atkinLehnerGroup N hN)
    (hneg : (-1 : GL (Fin 2) ℝ) ∈ H)
    (hT1 : transGL 1 ∈ H)
    (hsmall : ∀ (q : ℕ) (hq1 : 1 ≤ q) (_hqQ : q ≤ Nat.sqrt N) (a b : ℤ),
      Nat.Coprime q a.natAbs → Nat.Coprime q b.natAbs →
      (q : ℤ) ∣ (-1 - ((N / Nat.gcd N q : ℕ) : ℤ) * a * b) →
      smallDenomElem N hN q hq1 a b ∈ H) :
    H = atkinLehnerGroup N hN := by
  let Q : ℕ := Nat.sqrt N
  have hQ_pos : 1 ≤ Q := Nat.sqrt_pos.mpr hN
  -- Build a finite index set of pairs `(q, b)` with `1 ≤ q ≤ Q` and `-1 ≤ b ≤ Q + 1` with `gcd(q, b) = 1`.
  let candPairs : Finset (ℕ × ℤ) :=
    ((Finset.Icc 1 Q) ×ˢ (Finset.Icc (-1 : ℤ) ((Q : ℤ) + 1))).filter
      fun p => Nat.Coprime p.1 p.2.natAbs
  have h10_mem : ((1 : ℕ), (0 : ℤ)) ∈ candPairs := by
    simp only [candPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨⟨le_rfl, hQ_pos⟩, ⟨by omega, by omega⟩⟩, by simp⟩
  have : Nonempty {p : ℕ × ℤ // p ∈ candPairs} := ⟨⟨(1, 0), h10_mem⟩⟩
  -- For each `(q, b) ∈ candPairs`, select `a` via `exists_coprime_unit_congr`.
  let covElem : {p : ℕ × ℤ // p ∈ candPairs} → GL (Fin 2) ℝ := fun ⟨⟨q, b⟩, hp⟩ =>
    have hmem := Finset.mem_filter.mp hp
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_product.mp hmem.1).1).1
    have hcop : Nat.Coprime q b.natAbs := hmem.2
    let a : ℤ := Classical.choose (exists_coprime_unit_congr N hN hsf q hq1 b hcop)
    smallDenomElem N hN q hq1 a b
  refine height_generation hHG
    (fun g hg => by rw [atkinLehnerGroup_det_eq_one hg, abs_one])
    hT1
    (fun g hg hc => ?_)
    (atkinLehnerGroup_finite_lowerRows N hN)
    zero_lt_one
    (fun g hg hc => atkinLehnerGroup_lowerLeft_gap hg hc)
    covElem
    (fun ⟨⟨q, b⟩, hp⟩ => ?_)
    (fun ⟨⟨q, b⟩, hp⟩ => ?_)
    (fun x hx => ?_)
  · -- Stabilizer of `∞`
    obtain ⟨n, hcase⟩ := atkinLehnerGroup_stabilizer_infty hg hc
    rcases hcase with rfl | rfl
    · exact H.zpow_mem hT1 n
    · simpa using H.mul_mem hneg (H.zpow_mem hT1 n)
  · -- Each `covElem` belongs to `H`
    have hmem := Finset.mem_filter.mp hp
    have hq_bounds := Finset.mem_Icc.mp (Finset.mem_product.mp hmem.1).1
    have hq1 : 1 ≤ q := hq_bounds.1
    have hqQ : q ≤ Q := hq_bounds.2
    have hcop : Nat.Coprime q b.natAbs := hmem.2
    have ha_spec := Classical.choose_spec (exists_coprime_unit_congr N hN hsf q hq1 b hcop)
    exact hsmall q hq1 hqQ _ b ha_spec.1 hcop ha_spec.2
  · -- Nonzero lower-left entry of `covElem`
    have hmem := Finset.mem_filter.mp hp
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_product.mp hmem.1).1).1
    dsimp [covElem]
    rw [smallDenomElem_apply_10]
    have hN₁_pos : 0 < N / Nat.gcd N q :=
      Nat.div_pos (Nat.le_of_dvd hN (Nat.gcd_dvd_left N q)) (Nat.gcd_pos_of_pos_left q hN)
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    exact mul_ne_zero hq_pos.ne'
      (Real.sqrt_ne_zero'.mpr (by exact_mod_cast hN₁_pos))
  · -- Open isometric cover of `[0, 1]` via Dirichlet approximation `exists_coprime_small_denom_approx`
    obtain ⟨q, b, hq1, hqQ, hcop, hdist⟩ := exists_coprime_small_denom_approx Q hQ_pos x
    have hb_bounds : -1 ≤ b ∧ b ≤ (Q : ℤ) + 1 := by
      have hx0 : 0 ≤ x := hx.1
      have hx1 : x ≤ 1 := hx.2
      have h1 : -1 < (q : ℝ) * x - (b : ℝ) ∧ (q : ℝ) * x - (b : ℝ) < 1 := by
        have hlt1 : 1 / ((Q : ℝ) + 1) < 1 := by
          rw [div_lt_one (by positivity)]
          have : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_pos
          linarith
        exact ⟨by linarith [(abs_le.mp hdist).1], by linarith [(abs_le.mp hdist).2]⟩
      have hqx_nn : 0 ≤ (q : ℝ) * x := mul_nonneg (Nat.cast_nonneg q) hx0
      have hqx_le : (q : ℝ) * x ≤ (Q : ℝ) := by
        calc (q : ℝ) * x ≤ (q : ℝ) * 1 := mul_le_mul_of_nonneg_left hx1 (Nat.cast_nonneg q)
          _ = (q : ℝ) := mul_one _
          _ ≤ (Q : ℝ) := by exact_mod_cast hqQ
      have hb_gt : (-1 : ℝ) < (b : ℝ) := by linarith [h1.2]
      have hb_lt : (b : ℝ) < (Q : ℝ) + 1 := by linarith [h1.1]
      constructor
      · have : (-1 : ℤ) ≤ b := by
          by_contra hlt
          have : b ≤ -2 := by omega
          have : (b : ℝ) ≤ -2 := by exact_mod_cast this
          linarith
        exact this
      · have : b ≤ (Q : ℤ) + 1 := by
          by_contra hgt
          have : (Q : ℤ) + 2 ≤ b := by omega
          have : (Q : ℝ) + 2 ≤ (b : ℝ) := by exact_mod_cast this
          linarith
        exact this
    have hp_mem : (q, b) ∈ candPairs := by
      simp only [candPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨⟨hq1, hqQ⟩, hb_bounds⟩, hcop⟩
    refine ⟨⟨(q, b), hp_mem⟩, ?_⟩
    dsimp [covElem]
    rw [smallDenomElem_apply_10, smallDenomElem_apply_11]
    have hfac : (q : ℝ) * Real.sqrt ((N / Nat.gcd N q : ℕ) : ℝ) * x +
        -(b : ℝ) * Real.sqrt ((N / Nat.gcd N q : ℕ) : ℝ) =
        Real.sqrt ((N / Nat.gcd N q : ℕ) : ℝ) * ((q : ℝ) * x - (b : ℝ)) := by ring
    rw [hfac, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hN₁_le_N : ((N / Nat.gcd N q : ℕ) : ℝ) ≤ (N : ℝ) :=
      by exact_mod_cast Nat.div_le_self N (Nat.gcd N q)
    have hsN_lt : Real.sqrt (N : ℝ) < (Q : ℝ) + 1 := by
      have hN_lt : N < (Q + 1) ^ 2 := by
        dsimp [Q]
        simpa [sq] using Nat.lt_succ_sqrt N
      have hN_ltR : (N : ℝ) < ((Q : ℝ) + 1) ^ 2 := by exact_mod_cast hN_lt
      rw [← Real.sqrt_sq (show 0 ≤ (Q : ℝ) + 1 by positivity)]
      exact Real.sqrt_lt_sqrt (Nat.cast_nonneg N) hN_ltR
    calc Real.sqrt ((N / Nat.gcd N q : ℕ) : ℝ) * |(q : ℝ) * x - (b : ℝ)|
      _ ≤ Real.sqrt (N : ℝ) * (1 / ((Q : ℝ) + 1)) :=
          mul_le_mul (Real.sqrt_le_sqrt hN₁_le_N) hdist (abs_nonneg _) (Real.sqrt_nonneg _)
      _ = Real.sqrt (N : ℝ) / ((Q : ℝ) + 1) := mul_one_div _ _
      _ < 1 := (div_lt_one (by positivity)).mpr hsN_lt

/-- **Transitivity of `atkinLehnerGroup N hN` on Cusps**:
for any `γ₀ ∈ SL(2, ℤ)` (and thus any cusp `c = mapGL ℝ γ₀ • ∞` of `Γ₀(N)`), there exists an
element `g ∈ atkinLehnerGroup N hN` such that `g • (∞ : OnePoint ℝ) = mapGL ℝ γ₀ • ∞`. -/
theorem exists_atkinLehnerGroup_smul_infty_eq (N : ℕ) (hN : 0 < N) (hsf : Squarefree N)
    (γ₀ : SL(2, ℤ)) :
    ∃ g ∈ atkinLehnerGroup N hN,
      g • (∞ : OnePoint ℝ) = (mapGL ℝ γ₀) • (∞ : OnePoint ℝ) := by
  let a : ℤ := γ₀.1 0 0
  let c : ℤ := γ₀.1 1 0
  rcases eq_or_ne c 0 with hc0 | hc_ne
  · -- `γ₀ • ∞ = ∞`, take `g = 1`
    refine ⟨1, Subgroup.one_mem _, ?_⟩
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
    -- `gcd(a, c) = 1` from `det γ₀ = 1` and `gcd(N₁, c) = 1` from `Squarefree N`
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

end TruthMines.SquarefreeSmallConductorConverse
