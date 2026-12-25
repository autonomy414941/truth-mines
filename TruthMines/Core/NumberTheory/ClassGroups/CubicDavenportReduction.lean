module

public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import TruthMines.Core.NumberTheory.ClassGroups.CubicSquarefulTail

/-!
# Davenport `SL₂(ℤ)` Type-II reduction and uniform squareful-discriminant tail bound

This module completes the uniform squareful-discriminant tail bound for binary cubic forms over `ℤ`
(`posHessianBoxFinset X`), building on the three-zone fiber estimates of `CubicSquarefulTail`:

1. **Large-prime Type-I bound** (`card_typeI_large_le`): groups tuples with `l ∣ a, l ∣ b, l ∣ c`
   by `(a/l, b/l, p, sign U)` and uses `(a, b, p, U)` injectivity + `card_mod_in_real_Icc_le` on
   `c/l` to prove `#(typeIFinset l X) ≤ 6 * X^{7/4} / l^3 + 6 * X^{5/4} / l^2`.
2. **`SL₂(ℤ)` covariance, general Gauss reduction, and `≤ 9` orbit bound**:
   - `actCubicMat` and `actQuadMat` covariance for arbitrary `2 × 2` integer matrices,
   - `SL(2, ℤ)` (`Matrix.SpecialLinearGroup (Fin 2) ℤ`) covariance and constructive Gauss reduction `exists_sl2z_gauss_reduced`,
   - `genReducedCubicFinset Y` (`p > 0`, `p < 0`, `p = 0`) with `#(genReducedCubicFinset Y) ≤ C * Y`,
   - `card_sl2z_orbit_posHessianBox_le` (`≤ 9` reduced representatives per `SL₂(ℤ)`-orbit).
3. **8-line Davenport Type-II reduction** (`card_typeII_le`): maps every Type-II tuple for an odd
   prime `l ≥ 5` (`l^2 ∣ D(t)`, `¬ (l ∣ a ∧ l ∣ b ∧ l ∣ c)`) into at most `3` projective-root
   cosets over `ZMod l` attached to some `t'_red ∈ genReducedCubicFinset (X / l^2)`, proving
   `#(typeIIFinset l X) ≤ C_II * X / l^2`.
4. **Uniform squareful tail theorem** (`exists_Z_squarefulTail_le`): combines Type II (`l > Z`),
   Type I (`l ∣ p`), Type I (`¬ (l ∣ p), l ≤ X^{2/5}`), and Type I (`l > X^{2/5}`) to prove that
   `limsup_{X → ∞} #(squarefulTailFinset Z X) / X → 0` as `Z → ∞`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.ClassGroups

open Polynomial
open scoped MatrixGroups

/-! ### Part 1: Type-I Finset and large-prime Type-I bound -/

/-- Type-I squareful tuples in `posHessianBoxFinset X` at prime `l`: those whose Hessian
coefficients `(a, b, c) = hessianForm t` are all divisible by `l`. -/
def typeIFinset (l X : ℕ) : Finset (ℤ × ℤ × ℤ × ℤ) :=
  (posHessianBoxFinset X).filter fun t =>
    (l : ℤ) ∣ (hessianForm t).1 ∧ (l : ℤ) ∣ (hessianForm t).2.1 ∧ (l : ℤ) ∣ (hessianForm t).2.2

/-- Injectivity of `(hessianForm t, p, decide (0 ≤ U))` on `posHessianBoxFinset X`: fixing the
Hessian `(a, b, c)`, `p ≥ 1`, and the sign of `U = 2 a q₁ - b p` uniquely determines `(p, q₁, r₁, s)`. -/
private theorem posHessian_eq_of_hessianForm_p_signU {X : ℕ}
    {t₁ t₂ : ℤ × ℤ × ℤ × ℤ}
    (ht₁ : t₁ ∈ posHessianBoxFinset X) (ht₂ : t₂ ∈ posHessianBoxFinset X)
    (hh : hessianForm t₁ = hessianForm t₂) (hp : t₁.1 = t₂.1)
    (hsign : decide (0 ≤ 2 * (hessianForm t₁).1 * t₁.2.1 - (hessianForm t₁).2.1 * t₁.1) =
             decide (0 ≤ 2 * (hessianForm t₂).1 * t₂.2.1 - (hessianForm t₂).2.1 * t₂.1)) :
    t₁ = t₂ := by
  have hr₁ := (mem_posHessianBoxFinset_iff X t₁).mp ht₁ |>.1
  have hr₂ := (mem_posHessianBoxFinset_iff X t₂).mp ht₂ |>.1
  have hsyz₁ := (isPosHessianReduced_cusp_ineq hr₁).1
  have hsyz₂ := (isPosHessianReduced_cusp_ineq hr₂).1
  have hD_eq : hessianAbsDiscr t₁ = hessianAbsDiscr t₂ := by
    unfold hessianAbsDiscr; rw [hh]
  set a := (hessianForm t₁).1
  set b := (hessianForm t₁).2.1
  have ha_pos : 0 < a := hr₁.2.1
  have hp_pos : 0 < t₁.1 := hr₁.1
  set U₁ := 2 * a * t₁.2.1 - b * t₁.1
  set U₂ := 2 * a * t₂.2.1 - b * t₁.1
  have hU₂_def : 2 * (hessianForm t₂).1 * t₂.2.1 - (hessianForm t₂).2.1 * t₂.1 = U₂ := by
    dsimp [U₂, a, b]; rw [hh, hp]
  have hUsq : U₁ ^ 2 = U₂ ^ 2 := by
    change t₁.1 ^ 2 * hessianAbsDiscr t₁ + U₁ ^ 2 = 4 * a ^ 3 at hsyz₁
    rw [← hh, ← hp, ← hD_eq] at hsyz₂
    change t₁.1 ^ 2 * hessianAbsDiscr t₁ + U₂ ^ 2 = 4 * a ^ 3 at hsyz₂
    linarith
  have hU_eq : U₁ = U₂ := by
    have hor : U₁ = U₂ ∨ U₁ = -U₂ := sq_eq_sq_iff_eq_or_eq_neg.mp hUsq
    rcases hor with h | hneg
    · exact h
    · rw [hU₂_def] at hsign
      by_cases h0 : 0 ≤ U₁
      · have hb1 : decide (0 ≤ U₁) = true := decide_eq_true h0
        rw [hb1] at hsign
        have h02 : 0 ≤ U₂ := of_decide_eq_true hsign.symm
        linarith
      · have hb1 : decide (0 ≤ U₁) = false := decide_eq_false h0
        rw [hb1] at hsign
        have h02 : ¬ (0 ≤ U₂) := of_decide_eq_false hsign.symm
        linarith
  rcases t₁ with ⟨p₁, q₁, r₁, s₁⟩
  rcases t₂ with ⟨p₂, q₂, r₂, s₂⟩
  dsimp only at hp hU_eq ha_pos hp_pos
  cases hp
  have hq_eq : q₁ = q₂ := by
    have : (2 * a) * q₁ = (2 * a) * q₂ := by dsimp [U₁, U₂] at hU_eq; linarith
    exact mul_left_cancel₀ (by linarith) this
  cases hq_eq
  have ha_eq : q₁ ^ 2 - p₁ * r₁ = q₁ ^ 2 - p₁ * r₂ := congr_arg Prod.fst hh
  have hr_eq : r₁ = r₂ := by
    have : p₁ * r₁ = p₁ * r₂ := by linarith
    exact mul_left_cancel₀ (by linarith) this
  cases hr_eq
  have hb_eq : q₁ * r₁ - p₁ * s₁ = q₁ * r₁ - p₁ * s₂ := congr_arg (Prod.fst ∘ Prod.snd) hh
  have hs_eq : s₁ = s₂ := by
    have : p₁ * s₁ = p₁ * s₂ := by linarith
    exact mul_left_cancel₀ (by linarith) this
  cases hs_eq
  rfl

/-- **Large-prime Type-I bound**: for every prime `l` and `X ≥ 1`,
`#(typeIFinset l X) ≤ 6 * X^{7/4} / l^3 + 6 * X^{5/4} / l^2`. -/
theorem card_typeI_large_le {X l : ℕ} (hX : 1 ≤ X) (hl : l.Prime) :
    ((typeIFinset l X).card : ℝ) ≤
      6 * (X : ℝ) ^ ((7 : ℝ) / 4) / (l : ℝ) ^ 3 +
      6 * (X : ℝ) ^ ((5 : ℝ) / 4) / (l : ℝ) ^ 2 := by
  have hl1 : 1 ≤ l := hl.one_lt.le
  have hl_pos : (0 : ℝ) < (l : ℝ) := by positivity
  have hlZ_pos : (0 : ℤ) < (l : ℤ) := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
  let A_max : ℕ := Nat.floor (Real.sqrt (X : ℝ) / (l : ℝ))
  let P_max : ℕ := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4))
  have hA_le : (A_max : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) / (l : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Nat.floor_le (by positivity)
  have hP_le : (P_max : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := Nat.floor_le (by positivity)
  -- Index set of `(a', b') × p × sign_U`
  let AB_set : Finset (Σ _a' : ℕ, ℤ) :=
    (Finset.Icc 1 A_max).sigma fun a' => Finset.Icc (-(a' : ℤ)) (a' : ℤ)
  let Idx := AB_set ×ˢ (Finset.Icc (1 : ℤ) (P_max : ℤ) ×ˢ (Finset.univ : Finset Bool))
  let keyOf : ℤ × ℤ × ℤ × ℤ → (Σ _a' : ℕ, ℤ) × ℤ × Bool := fun t =>
    (⟨((hessianForm t).1 / (l : ℤ)).toNat, (hessianForm t).2.1 / (l : ℤ)⟩,
     t.1,
     decide (0 ≤ 2 * (hessianForm t).1 * t.2.1 - (hessianForm t).2.1 * t.1))
  -- Every `t ∈ typeIFinset l X` maps into `Idx`
  have hkey_mem : ∀ t ∈ typeIFinset l X, keyOf t ∈ Idx := by
    intro t ht
    obtain ⟨htB, ⟨a', ha'⟩, ⟨b', hb'⟩, _⟩ := Finset.mem_filter.mp ht
    have hred := (mem_posHessianBoxFinset_iff X t).mp htB |>.1
    have hD_le := (mem_posHessianBoxFinset_iff X t).mp htB |>.2
    have h3a2 := three_mul_a_sq_le_hessianAbsDiscr hred
    have ha_pos : 0 < (hessianForm t).1 := hred.2.1
    have ha'_pos : 1 ≤ a' := by nlinarith
    have ha'_div : (hessianForm t).1 / (l : ℤ) = a' := by
      rw [ha', Int.mul_ediv_cancel_left _ hlZ_pos.ne']
    have hb'_div : (hessianForm t).2.1 / (l : ℤ) = b' := by
      rw [hb', Int.mul_ediv_cancel_left _ hlZ_pos.ne']
    have ha'_le : a'.toNat ≤ A_max := by
      apply Nat.le_floor
      rw [le_div_iff₀ hl_pos]
      have hsq : ((a'.toNat : ℝ) * (l : ℝ)) ^ 2 ≤ (X : ℝ) := by
        have ha_eq_Z : ((a'.toNat : ℤ) * (l : ℤ)) = (hessianForm t).1 := by
          rw [Int.toNat_of_nonneg (by omega), mul_comm, ← ha']
        have hZ : ((a'.toNat : ℤ) * (l : ℤ)) ^ 2 ≤ (X : ℤ) := by
          rw [ha_eq_Z]; nlinarith
        exact_mod_cast hZ
      have hnn : 0 ≤ (a'.toNat : ℝ) * (l : ℝ) := by positivity
      calc (a'.toNat : ℝ) * (l : ℝ) = Real.sqrt (((a'.toNat : ℝ) * (l : ℝ)) ^ 2) :=
            (Real.sqrt_sq hnn).symm
        _ ≤ Real.sqrt (X : ℝ) := Real.sqrt_le_sqrt hsq
    have hb'_lo : -(a' : ℤ) ≤ b' := by
      have : -((l : ℤ) * a') < (l : ℤ) * b' := by rw [← ha', ← hb']; exact hred.2.2.2.1
      nlinarith
    have hb'_hi : b' ≤ a' := by
      have : (l : ℤ) * b' ≤ (l : ℤ) * a' := by rw [← ha', ← hb']; exact hred.2.2.2.2.1
      nlinarith
    rcases t with ⟨p, q₁, r₁, s⟩
    have hw := posHessian_real_windows hX htB
    have hp_nn : 0 ≤ p := by linarith [hw.1]
    have hp_le : p ≤ (P_max : ℤ) := by
      have hfl : p.toNat ≤ P_max := Nat.le_floor (by
        have : (p.toNat : ℝ) = (p : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hp_nn
        rw [this]; exact hw.2.1)
      have hZ : (p.toNat : ℤ) ≤ (P_max : ℤ) := by exact_mod_cast hfl
      rwa [Int.toNat_of_nonneg hp_nn] at hZ
    simp only [Idx, AB_set, keyOf, Finset.mem_product, Finset.mem_sigma, Finset.mem_Icc,
      Finset.mem_univ, and_true]
    rw [ha'_div, hb'_div]
    refine ⟨⟨⟨by omega, ha'_le⟩, ?_, ?_⟩, hw.1, hp_le⟩
    · rw [Int.toNat_of_nonneg (by omega)]; exact hb'_lo
    · rw [Int.toNat_of_nonneg (by omega)]; exact hb'_hi
  -- Bound each `keyOf`-fiber by `(X / (l^2 * a')) + 1` via `c' = c / l`
  let F := typeIFinset l X
  have hfiber_bound : ∀ idx ∈ Idx,
      (((F.filter (fun t => keyOf t = idx)).card : ℕ) : ℝ) ≤
        (X : ℝ) / ((l : ℝ) ^ 2 * (idx.1.1 : ℝ)) + 1 := by
    rintro ⟨⟨a', b'⟩, p, sgn⟩ hidx
    have ha'1 : 1 ≤ a' := (Finset.mem_Icc.mp (Finset.mem_sigma.mp (Finset.mem_product.mp hidx).1).1).1
    have ha'_pos : (0 : ℝ) < (a' : ℝ) := by positivity
    let Fib := F.filter (fun t => keyOf t = (⟨a', b'⟩, p, sgn))
    let cOf : ℤ × ℤ × ℤ × ℤ → ℤ := fun t => (hessianForm t).2.2 / (l : ℤ)
    have hinj_c : Set.InjOn cOf (Fib : Set _) := by
      intro t₁ h₁ t₂ h₂ hc_eq
      obtain ⟨ht₁F, hk₁⟩ := Finset.mem_filter.mp h₁
      obtain ⟨ht₂F, hk₂⟩ := Finset.mem_filter.mp h₂
      obtain ⟨ht₁B, ⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩, ⟨c₁, hc₁⟩⟩ := Finset.mem_filter.mp ht₁F
      obtain ⟨ht₂B, ⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩, ⟨c₂, hc₂⟩⟩ := Finset.mem_filter.mp ht₂F
      have hr₁ := (mem_posHessianBoxFinset_iff X t₁).mp ht₁B |>.1
      have hr₂ := (mem_posHessianBoxFinset_iff X t₂).mp ht₂B |>.1
      have ha₁_nn : 0 ≤ a₁ := by have := hr₁.2.1; nlinarith
      have ha₂_nn : 0 ≤ a₂ := by have := hr₂.2.1; nlinarith
      have ha₁_div : (hessianForm t₁).1 / (l : ℤ) = a₁ := by
        rw [ha₁, Int.mul_ediv_cancel_left _ hlZ_pos.ne']
      have ha₂_div : (hessianForm t₂).1 / (l : ℤ) = a₂ := by
        rw [ha₂, Int.mul_ediv_cancel_left _ hlZ_pos.ne']
      have hb₁_div : (hessianForm t₁).2.1 / (l : ℤ) = b₁ := by
        rw [hb₁, Int.mul_ediv_cancel_left _ hlZ_pos.ne']
      have hb₂_div : (hessianForm t₂).2.1 / (l : ℤ) = b₂ := by
        rw [hb₂, Int.mul_ediv_cancel_left _ hlZ_pos.ne']
      have hc₁_div : cOf t₁ = c₁ := by
        dsimp [cOf]; rw [hc₁, Int.mul_ediv_cancel_left _ hlZ_pos.ne']
      have hc₂_div : cOf t₂ = c₂ := by
        dsimp [cOf]; rw [hc₂, Int.mul_ediv_cancel_left _ hlZ_pos.ne']
      have hk_eq : keyOf t₁ = keyOf t₂ := hk₁.trans hk₂.symm
      dsimp only [keyOf] at hk_eq
      rw [ha₁_div, ha₂_div, hb₁_div, hb₂_div] at hk_eq
      have h_ab := congr_arg Prod.fst hk_eq
      have h_a_nat : a₁.toNat = a₂.toNat := congr_arg Sigma.fst h_ab
      have h_a : a₁ = a₂ := by
        rw [← Int.toNat_of_nonneg ha₁_nn, ← Int.toNat_of_nonneg ha₂_nn, h_a_nat]
      have h_b : b₁ = b₂ := by
        subst h_a
        exact eq_of_heq (Sigma.mk.inj_iff.mp h_ab).2
      have h_c : c₁ = c₂ := by rw [← hc₁_div, ← hc₂_div, hc_eq]
      have hh_eq : hessianForm t₁ = hessianForm t₂ := by
        ext
        · rw [ha₁, ha₂, h_a]
        · exact (hb₁.trans (h_b ▸ rfl)).trans hb₂.symm
        · exact (hc₁.trans (h_c ▸ rfl)).trans hc₂.symm
      exact posHessian_eq_of_hessianForm_p_signU ht₁B ht₂B hh_eq
        (congr_arg (Prod.fst ∘ Prod.snd) hk_eq)
        (congr_arg (Prod.snd ∘ Prod.snd) hk_eq)
    rw [← Finset.card_image_of_injOn hinj_c]
    set α_c : ℝ := (b' : ℝ) ^ 2 / (4 * (a' : ℝ))
    set β_c : ℝ := ((b' : ℝ) ^ 2 + (X : ℝ) / (l : ℝ) ^ 2) / (4 * (a' : ℝ))
    have hαβ : α_c ≤ β_c := by
      dsimp [α_c, β_c]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have : 0 ≤ (X : ℝ) / (l : ℝ) ^ 2 := by positivity
      linarith
    have hc_mod := card_mod_in_real_Icc_le (m := 1) le_rfl hαβ (Fib.image cOf)
      (fun c' hc' => by
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hc'
        obtain ⟨htF, hk⟩ := Finset.mem_filter.mp ht
        obtain ⟨htB, ⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩, ⟨c₁, hc₁⟩⟩ := Finset.mem_filter.mp htF
        have hred := (mem_posHessianBoxFinset_iff X t).mp htB |>.1
        have hD_le := (mem_posHessianBoxFinset_iff X t).mp htB |>.2
        have hD_pos : 0 < hessianAbsDiscr t := hred.2.2.2.2.2.2
        have ha₁_nn : 0 ≤ a₁ := by have := hred.2.1; nlinarith
        have ha₁_div : (hessianForm t).1 / (l : ℤ) = a₁ := by
          rw [ha₁, Int.mul_ediv_cancel_left _ hlZ_pos.ne']
        have hb₁_div : (hessianForm t).2.1 / (l : ℤ) = b₁ := by
          rw [hb₁, Int.mul_ediv_cancel_left _ hlZ_pos.ne']
        have hc₁_div : cOf t = c₁ := by
          dsimp [cOf]; rw [hc₁, Int.mul_ediv_cancel_left _ hlZ_pos.ne']
        dsimp only [keyOf] at hk
        rw [ha₁_div, hb₁_div] at hk
        have h_ab := congr_arg Prod.fst hk
        have ha_eq : a₁ = (a' : ℤ) := by
          have hnat : a₁.toNat = a' := congr_arg Sigma.fst h_ab
          rw [← hnat, Int.toNat_of_nonneg ha₁_nn]
        have hb_eq : b₁ = b' := by
          have hsigma : (⟨a₁.toNat, b₁⟩ : Σ _a' : ℕ, ℤ) = ⟨a', b'⟩ := h_ab
          have h1 : a₁.toNat = a' := congr_arg Sigma.fst hsigma
          cases h1
          exact eq_of_heq (Sigma.mk.inj_iff.mp hsigma).2
        have hD_factor : hessianAbsDiscr t = (l : ℤ) ^ 2 * (4 * (a' : ℤ) * c₁ - b' ^ 2) := by
          unfold hessianAbsDiscr
          dsimp only
          rw [ha₁, hb₁, hc₁, ha_eq, hb_eq]
          ring
        have hD'_pos : 0 < 4 * (a' : ℤ) * c₁ - b' ^ 2 := by
          rw [hD_factor] at hD_pos; nlinarith
        have hD'_le_R : 4 * (a' : ℝ) * (c₁ : ℝ) - (b' : ℝ) ^ 2 ≤ (X : ℝ) / (l : ℝ) ^ 2 := by
          rw [le_div_iff₀ (sq_pos_of_pos hl_pos)]
          have hZ : (4 * (a' : ℤ) * c₁ - b' ^ 2) * (l : ℤ) ^ 2 ≤ (X : ℤ) := by linarith
          exact_mod_cast hZ
        have hD'_nn_R : 0 ≤ 4 * (a' : ℝ) * (c₁ : ℝ) - (b' : ℝ) ^ 2 := by
          exact_mod_cast hD'_pos.le
        rw [hc₁_div]
        dsimp [α_c, β_c]
        constructor
        · rw [div_le_iff₀ (by positivity)]; linarith
        · rw [le_div_iff₀ (by positivity)]; linarith)
      (fun _ _ _ _ => one_dvd _)
    simp only [Nat.cast_one, div_one] at hc_mod
    have hw_c : β_c - α_c ≤ (X : ℝ) / ((l : ℝ) ^ 2 * (a' : ℝ)) := by
      dsimp [α_c, β_c]
      have hdiff : ((b' : ℝ) ^ 2 + (X : ℝ) / (l : ℝ) ^ 2) / (4 * (a' : ℝ)) -
          (b' : ℝ) ^ 2 / (4 * (a' : ℝ)) =
          (1 / 4 : ℝ) * ((X : ℝ) / ((l : ℝ) ^ 2 * (a' : ℝ))) := by
        field_simp [hl_pos.ne', ha'_pos.ne']; ring
      rw [hdiff]
      have : 0 ≤ (X : ℝ) / ((l : ℝ) ^ 2 * (a' : ℝ)) := by positivity
      linarith
    linarith
  -- Sum `hfiber_bound` over `Idx`
  have hF_card : F.card = ∑ idx ∈ F.image keyOf, (F.filter (fun t => keyOf t = idx)).card :=
    Finset.card_eq_sum_card_image keyOf F
  have himg_sub : F.image keyOf ⊆ Idx := by
    intro idx hidx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hidx
    exact hkey_mem t ht
  have hF_le_Idx : (F.card : ℝ) ≤
      ∑ idx ∈ Idx, ((X : ℝ) / ((l : ℝ) ^ 2 * (idx.1.1 : ℝ)) + 1) := by
    rw [hF_card, Nat.cast_sum]
    calc (∑ idx ∈ F.image keyOf, ((F.filter (fun t => keyOf t = idx)).card : ℝ))
        ≤ ∑ idx ∈ Idx, ((F.filter (fun t => keyOf t = idx)).card : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun _ _ _ => Nat.cast_nonneg _)
      _ ≤ ∑ idx ∈ Idx, ((X : ℝ) / ((l : ℝ) ^ 2 * (idx.1.1 : ℝ)) + 1) :=
          Finset.sum_le_sum hfiber_bound
  -- Evaluate the sum over `Idx = AB_set ×ˢ (Icc 1 P_max ×ˢ univ_Bool)`
  have hsum_Idx : (∑ idx ∈ Idx, ((X : ℝ) / ((l : ℝ) ^ 2 * (idx.1.1 : ℝ)) + 1)) ≤
      6 * (X : ℝ) ^ ((7 : ℝ) / 4) / (l : ℝ) ^ 3 +
      6 * (X : ℝ) ^ ((5 : ℝ) / 4) / (l : ℝ) ^ 2 := by
    dsimp only [Idx]
    rw [Finset.sum_product]
    have hcard_PB : (((Finset.Icc (1 : ℤ) (P_max : ℤ)) ×ˢ (Finset.univ : Finset Bool)).card : ℝ) ≤
        2 * (X : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, Int.card_Icc]
      have hP_card : ((P_max : ℤ) + 1 - 1).toNat = P_max := by omega
      rw [hP_card, Nat.cast_mul, Nat.cast_ofNat]
      linarith
    have hstep1 : (∑ ab ∈ AB_set,
          ∑ _pb ∈ (Finset.Icc (1 : ℤ) (P_max : ℤ)) ×ˢ (Finset.univ : Finset Bool),
            ((X : ℝ) / ((l : ℝ) ^ 2 * (ab.1 : ℝ)) + 1)) ≤
        (2 * (X : ℝ) ^ ((1 : ℝ) / 4)) *
          ∑ ab ∈ AB_set, ((X : ℝ) / ((l : ℝ) ^ 2 * (ab.1 : ℝ)) + 1) := by
      simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_right hcard_PB ?_
      exact Finset.sum_nonneg fun ab _ => by positivity
    have hAB_le : (∑ ab ∈ AB_set, ((X : ℝ) / ((l : ℝ) ^ 2 * (ab.1 : ℝ)) + 1)) ≤
        3 * (X : ℝ) ^ ((3 : ℝ) / 2) / (l : ℝ) ^ 3 + 3 * (X : ℝ) / (l : ℝ) ^ 2 := by
      dsimp only [AB_set]
      rw [Finset.sum_sigma]
      have hinner : ∀ a' ∈ Finset.Icc 1 A_max,
          (∑ _b' ∈ Finset.Icc (-(a' : ℤ)) (a' : ℤ),
            ((X : ℝ) / ((l : ℝ) ^ 2 * (a' : ℝ)) + 1)) ≤
          3 * (X : ℝ) / (l : ℝ) ^ 2 + 3 * (a' : ℝ) := by
        intro a' ha'
        have ha'1 : 1 ≤ a' := (Finset.mem_Icc.mp ha').1
        have ha'_pos : (0 : ℝ) < (a' : ℝ) := by positivity
        rw [Finset.sum_const, nsmul_eq_mul, Int.card_Icc]
        have h2a : (((a' : ℤ) + 1 - -(a' : ℤ)).toNat : ℝ) ≤ 3 * (a' : ℝ) := by
          have : ((a' : ℤ) + 1 - -(a' : ℤ)).toNat = 2 * a' + 1 := by omega
          rw [this]; push_cast
          have : (1 : ℝ) ≤ (a' : ℝ) := by exact_mod_cast ha'1
          linarith
        calc (((a' : ℤ) + 1 - -(a' : ℤ)).toNat : ℝ) * ((X : ℝ) / ((l : ℝ) ^ 2 * (a' : ℝ)) + 1)
            ≤ (3 * (a' : ℝ)) * ((X : ℝ) / ((l : ℝ) ^ 2 * (a' : ℝ)) + 1) :=
              mul_le_mul_of_nonneg_right h2a (by positivity)
          _ = 3 * (X : ℝ) / (l : ℝ) ^ 2 + 3 * (a' : ℝ) := by
              field_simp [hl_pos.ne', ha'_pos.ne']
      have hsum_a' : (∑ a' ∈ Finset.Icc 1 A_max, (3 * (X : ℝ) / (l : ℝ) ^ 2 + 3 * (a' : ℝ))) ≤
          3 * (X : ℝ) ^ ((3 : ℝ) / 2) / (l : ℝ) ^ 3 + 3 * (X : ℝ) / (l : ℝ) ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
        have hcA : ((Finset.Icc 1 A_max).card : ℝ) ≤ (A_max : ℝ) := by
          have : (Finset.Icc 1 A_max).card ≤ A_max := by rw [Nat.card_Icc]; omega
          exact_mod_cast this
        have h1 : ((Finset.Icc 1 A_max).card : ℝ) * (3 * (X : ℝ) / (l : ℝ) ^ 2) ≤
            3 * (X : ℝ) ^ ((3 : ℝ) / 2) / (l : ℝ) ^ 3 := by
          calc ((Finset.Icc 1 A_max).card : ℝ) * (3 * (X : ℝ) / (l : ℝ) ^ 2)
              ≤ ((X : ℝ) ^ ((1 : ℝ) / 2) / (l : ℝ)) * (3 * (X : ℝ) / (l : ℝ) ^ 2) :=
                mul_le_mul_of_nonneg_right (le_trans hcA hA_le) (by positivity)
            _ = 3 * ((X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ)) / (l : ℝ) ^ 3 := by ring
            _ = 3 * (X : ℝ) ^ ((3 : ℝ) / 2) / (l : ℝ) ^ 3 := by
                have hX32 : (X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) = (X : ℝ) ^ ((3 : ℝ) / 2) := by
                  conv_lhs => rhs; rw [← Real.rpow_one (X : ℝ)]
                  rw [← Real.rpow_add hX_pos]; norm_num
                rw [hX32]
        have h2 : 3 * (∑ x ∈ Finset.Icc 1 A_max, (x : ℝ)) ≤ 3 * (X : ℝ) / (l : ℝ) ^ 2 := by
          have hsum_lin : (∑ x ∈ Finset.Icc 1 A_max, (x : ℝ)) ≤ (A_max : ℝ) ^ 2 := by
            calc (∑ x ∈ Finset.Icc 1 A_max, (x : ℝ))
                ≤ ∑ _x ∈ Finset.Icc 1 A_max, (A_max : ℝ) :=
                  Finset.sum_le_sum fun k hk => by exact_mod_cast (Finset.mem_Icc.mp hk).2
              _ = ((Finset.Icc 1 A_max).card : ℝ) * (A_max : ℝ) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (A_max : ℝ) ^ 2 := by
                  rw [sq]
                  exact mul_le_mul_of_nonneg_right hcA (Nat.cast_nonneg A_max)
          have hA2_le : (A_max : ℝ) ^ 2 ≤ (X : ℝ) / (l : ℝ) ^ 2 := by
            calc (A_max : ℝ) ^ 2 ≤ ((X : ℝ) ^ ((1 : ℝ) / 2) / (l : ℝ)) ^ 2 :=
                  pow_le_pow_left₀ (Nat.cast_nonneg _) hA_le 2
              _ = ((X : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 / (l : ℝ) ^ 2 := div_pow _ _ 2
              _ = (X : ℝ) / (l : ℝ) ^ 2 := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
          calc 3 * (∑ x ∈ Finset.Icc 1 A_max, (x : ℝ))
              ≤ 3 * ((X : ℝ) / (l : ℝ) ^ 2) := by linarith
            _ = 3 * (X : ℝ) / (l : ℝ) ^ 2 := by ring
        linarith
      exact le_trans (Finset.sum_le_sum hinner) hsum_a'
    have hX74 : (X : ℝ) ^ ((1 : ℝ) / 4) * (X : ℝ) ^ ((3 : ℝ) / 2) = (X : ℝ) ^ ((7 : ℝ) / 4) := by
      rw [← Real.rpow_add hX_pos]; norm_num
    have hX54 : (X : ℝ) ^ ((1 : ℝ) / 4) * (X : ℝ) = (X : ℝ) ^ ((5 : ℝ) / 4) := by
      conv_lhs => rhs; rw [← Real.rpow_one (X : ℝ)]
      rw [← Real.rpow_add hX_pos]; norm_num
    calc (∑ ab ∈ AB_set,
            ∑ _pb ∈ (Finset.Icc (1 : ℤ) (P_max : ℤ)) ×ˢ (Finset.univ : Finset Bool),
              ((X : ℝ) / ((l : ℝ) ^ 2 * (ab.1 : ℝ)) + 1))
        ≤ (2 * (X : ℝ) ^ ((1 : ℝ) / 4)) *
            (3 * (X : ℝ) ^ ((3 : ℝ) / 2) / (l : ℝ) ^ 3 + 3 * (X : ℝ) / (l : ℝ) ^ 2) :=
          le_trans hstep1 (mul_le_mul_of_nonneg_left hAB_le (by positivity))
      _ = 6 * ((X : ℝ) ^ ((1 : ℝ) / 4) * (X : ℝ) ^ ((3 : ℝ) / 2)) / (l : ℝ) ^ 3 +
          6 * ((X : ℝ) ^ ((1 : ℝ) / 4) * (X : ℝ)) / (l : ℝ) ^ 2 := by ring
      _ = 6 * (X : ℝ) ^ ((7 : ℝ) / 4) / (l : ℝ) ^ 3 +
          6 * (X : ℝ) ^ ((5 : ℝ) / 4) / (l : ℝ) ^ 2 := by rw [hX74, hX54]
  exact le_trans hF_le_Idx hsum_Idx

/-! ### Part 2: `2 × 2` integer matrix covariance, `SL₂(ℤ)`, and Gauss reduction -/

/-- Contravariant action of a `2 × 2` integer matrix `((u, v), (w, z))` on an integer-binomial
binary cubic form `(p, q₁, r₁, s)` representing `F(x, y) = p x^3 + 3 q₁ x^2 y + 3 r₁ x y^2 + s y^3`. -/
def actCubicMat (u v w z : ℤ) (t : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  let p := t.1
  let q₁ := t.2.1
  let r₁ := t.2.2.1
  let s := t.2.2.2
  (p * u ^ 3 + 3 * q₁ * u ^ 2 * w + 3 * r₁ * u * w ^ 2 + s * w ^ 3,
   p * u ^ 2 * v + q₁ * (2 * u * v * w + u ^ 2 * z) +
     r₁ * (v * w ^ 2 + 2 * u * w * z) + s * w ^ 2 * z,
   p * u * v ^ 2 + q₁ * (v ^ 2 * w + 2 * u * v * z) +
     r₁ * (2 * v * w * z + u * z ^ 2) + s * w * z ^ 2,
   p * v ^ 3 + 3 * q₁ * v ^ 2 * z + 3 * r₁ * v * z ^ 2 + s * z ^ 3)

/-- Contravariant action of a `2 × 2` integer matrix `((u, v), (w, z))` on a binary quadratic form
`(a, b, c)` representing `Q(x, y) = a x^2 + b x y + c y^2`. -/
def actQuadMat (u v w z : ℤ) (q : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  let a := q.1
  let b := q.2.1
  let c := q.2.2
  (a * u ^ 2 + b * u * w + c * w ^ 2,
   2 * a * u * v + b * (u * z + v * w) + 2 * c * w * z,
   a * v ^ 2 + b * v * z + c * z ^ 2)

theorem actCubicMat_id (t : ℤ × ℤ × ℤ × ℤ) : actCubicMat 1 0 0 1 t = t := by
  rcases t with ⟨p, q₁, r₁, s⟩
  unfold actCubicMat
  dsimp only
  refine Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))

theorem actQuadMat_id (q : ℤ × ℤ × ℤ) : actQuadMat 1 0 0 1 q = q := by
  rcases q with ⟨a, b, c⟩
  unfold actQuadMat
  dsimp only
  refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

theorem actCubicMat_comp (u₁ v₁ w₁ z₁ u₂ v₂ w₂ z₂ : ℤ) (t : ℤ × ℤ × ℤ × ℤ) :
    actCubicMat u₂ v₂ w₂ z₂ (actCubicMat u₁ v₁ w₁ z₁ t) =
      actCubicMat (u₁ * u₂ + v₁ * w₂) (u₁ * v₂ + v₁ * z₂)
        (w₁ * u₂ + z₁ * w₂) (w₁ * v₂ + z₁ * z₂) t := by
  rcases t with ⟨p, q₁, r₁, s⟩
  unfold actCubicMat
  dsimp only
  refine Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))

theorem actQuadMat_comp (u₁ v₁ w₁ z₁ u₂ v₂ w₂ z₂ : ℤ) (q : ℤ × ℤ × ℤ) :
    actQuadMat u₂ v₂ w₂ z₂ (actQuadMat u₁ v₁ w₁ z₁ q) =
      actQuadMat (u₁ * u₂ + v₁ * w₂) (u₁ * v₂ + v₁ * z₂)
        (w₁ * u₂ + z₁ * w₂) (w₁ * v₂ + z₁ * z₂) q := by
  rcases q with ⟨a, b, c⟩
  unfold actQuadMat
  dsimp only
  refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

theorem hessianForm_actCubicMat (u v w z : ℤ) (t : ℤ × ℤ × ℤ × ℤ) :
    let d := u * z - v * w
    let q' := actQuadMat u v w z (hessianForm t)
    hessianForm (actCubicMat u v w z t) = (d ^ 2 * q'.1, d ^ 2 * q'.2.1, d ^ 2 * q'.2.2) := by
  rcases t with ⟨p, q₁, r₁, s⟩
  unfold hessianForm actCubicMat actQuadMat
  dsimp only
  refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

theorem quadDiscr_actQuadMat (u v w z : ℤ) (q : ℤ × ℤ × ℤ) :
    let q' := actQuadMat u v w z q
    4 * q'.1 * q'.2.2 - q'.2.1 ^ 2 =
      (u * z - v * w) ^ 2 * (4 * q.1 * q.2.2 - q.2.1 ^ 2) := by
  rcases q with ⟨a, b, c⟩
  unfold actQuadMat
  dsimp only
  ring

theorem hessianAbsDiscr_actCubicMat (u v w z : ℤ) (t : ℤ × ℤ × ℤ × ℤ) :
    hessianAbsDiscr (actCubicMat u v w z t) =
      (u * z - v * w) ^ 6 * hessianAbsDiscr t := by
  unfold hessianAbsDiscr
  rw [hessianForm_actCubicMat]
  dsimp only
  have hq := quadDiscr_actQuadMat u v w z (hessianForm t)
  dsimp only at hq
  calc 4 * ((u * z - v * w) ^ 2 * (actQuadMat u v w z (hessianForm t)).1) *
        ((u * z - v * w) ^ 2 * (actQuadMat u v w z (hessianForm t)).2.2) -
        ((u * z - v * w) ^ 2 * (actQuadMat u v w z (hessianForm t)).2.1) ^ 2
      = (u * z - v * w) ^ 4 *
          (4 * (actQuadMat u v w z (hessianForm t)).1 *
            (actQuadMat u v w z (hessianForm t)).2.2 -
            (actQuadMat u v w z (hessianForm t)).2.1 ^ 2) := by ring
    _ = (u * z - v * w) ^ 6 *
          (4 * (hessianForm t).1 * (hessianForm t).2.2 - (hessianForm t).2.1 ^ 2) := by
        rw [hq]; ring

private theorem sl2z_det_eq (g : SL(2, ℤ)) :
    g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
  have h := g.2
  rwa [Matrix.det_fin_two] at h

private def sl2zLower (k : ℤ) : SL(2, ℤ) :=
  ⟨!![1, 0; k, 1], by simp [Matrix.det_fin_two_of]⟩

def actCubic (g : SL(2, ℤ)) (t : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  actCubicMat (g.1 0 0) (g.1 0 1) (g.1 1 0) (g.1 1 1) t

def actQuad (g : SL(2, ℤ)) (q : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  actQuadMat (g.1 0 0) (g.1 0 1) (g.1 1 0) (g.1 1 1) q

theorem actCubic_one (t : ℤ × ℤ × ℤ × ℤ) : actCubic 1 t = t := by
  unfold actCubic
  simpa using actCubicMat_id t

theorem actQuad_one (q : ℤ × ℤ × ℤ) : actQuad 1 q = q := by
  unfold actQuad
  simpa using actQuadMat_id q

theorem actCubic_mul (g₁ g₂ : SL(2, ℤ)) (t : ℤ × ℤ × ℤ × ℤ) :
    actCubic (g₁ * g₂) t = actCubic g₂ (actCubic g₁ t) := by
  unfold actCubic
  rw [actCubicMat_comp]
  simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem actQuad_mul (g₁ g₂ : SL(2, ℤ)) (q : ℤ × ℤ × ℤ) :
    actQuad (g₁ * g₂) q = actQuad g₂ (actQuad g₁ q) := by
  unfold actQuad
  rw [actQuadMat_comp]
  simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem actCubic_inv_cancel (g : SL(2, ℤ)) (t : ℤ × ℤ × ℤ × ℤ) :
    actCubic g⁻¹ (actCubic g t) = t := by
  rw [← actCubic_mul, mul_inv_cancel, actCubic_one]

theorem actCubic_inv_left (g : SL(2, ℤ)) (t : ℤ × ℤ × ℤ × ℤ) :
    actCubic g (actCubic g⁻¹ t) = t := by
  rw [← actCubic_mul, inv_mul_cancel, actCubic_one]

theorem actQuad_inv_cancel (g : SL(2, ℤ)) (q : ℤ × ℤ × ℤ) :
    actQuad g⁻¹ (actQuad g q) = q := by
  rw [← actQuad_mul, mul_inv_cancel, actQuad_one]

theorem hessianForm_actCubic (g : SL(2, ℤ)) (t : ℤ × ℤ × ℤ × ℤ) :
    hessianForm (actCubic g t) = actQuad g (hessianForm t) := by
  unfold actCubic actQuad
  rw [hessianForm_actCubicMat, sl2z_det_eq g]
  simp

theorem hessianAbsDiscr_actCubic (g : SL(2, ℤ)) (t : ℤ × ℤ × ℤ × ℤ) :
    hessianAbsDiscr (actCubic g t) = hessianAbsDiscr t := by
  unfold actCubic
  rw [hessianAbsDiscr_actCubicMat, sl2z_det_eq g]
  simp

theorem quadDiscr_actQuad (g : SL(2, ℤ)) (q : ℤ × ℤ × ℤ) :
    4 * (actQuad g q).1 * (actQuad g q).2.2 - (actQuad g q).2.1 ^ 2 =
      4 * q.1 * q.2.2 - q.2.1 ^ 2 := by
  unfold actQuad
  rw [quadDiscr_actQuadMat, sl2z_det_eq g]
  simp

/-- Constructive `SL₂(ℤ)` Gauss reduction for any positive-definite integer binary quadratic form
`q = (a, b, c)` (`0 < a`, `0 < 4 a c - b^2`). -/
theorem exists_sl2z_gauss_reduced (q : ℤ × ℤ × ℤ)
    (ha : 0 < q.1) (hD : 0 < 4 * q.1 * q.2.2 - q.2.1 ^ 2) :
    ∃ g : SL(2, ℤ),
      let q' := actQuad g q
      0 < q'.1 ∧ q'.1 ≤ q'.2.2 ∧ -q'.1 < q'.2.1 ∧ q'.2.1 ≤ q'.1 ∧
        (q'.1 = q'.2.2 → 0 ≤ q'.2.1) := by
  suffices h : ∀ n : ℕ, ∀ q : ℤ × ℤ × ℤ, q.1.toNat = n → 0 < q.1 →
      0 < 4 * q.1 * q.2.2 - q.2.1 ^ 2 →
      ∃ g : SL(2, ℤ),
        let q' := actQuad g q
        0 < q'.1 ∧ q'.1 ≤ q'.2.2 ∧ -q'.1 < q'.2.1 ∧ q'.2.1 ≤ q'.1 ∧
          (q'.1 = q'.2.2 → 0 ≤ q'.2.1) from
    h q.1.toNat q rfl ha hD
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rintro ⟨a, b, c⟩ rfl ha hD
    dsimp only at ha hD
    let m : ℤ := (b + a - 1) / (2 * a)
    let r : ℤ := (b + a - 1) % (2 * a)
    have h2a_pos : 0 < 2 * a := by omega
    have hdiv_mod : (2 * a) * m + r = b + a - 1 := Int.mul_ediv_add_emod (b + a - 1) (2 * a)
    have hr_nn : 0 ≤ r := Int.emod_nonneg _ h2a_pos.ne'
    have hr_lt : r < 2 * a := Int.emod_lt_of_pos _ h2a_pos
    let gT : SL(2, ℤ) := ModularGroup.T ^ (-m)
    let q₁ := actQuad gT (a, b, c)
    have hq₁_a : q₁.1 = a := by
      simp [q₁, actQuad, actQuadMat, gT, ModularGroup.coe_T_zpow]
    have hq₁_b : q₁.2.1 = r - a + 1 := by
      have : q₁.2.1 = b + 2 * a * (-m) := by
        simp [q₁, actQuad, actQuadMat, gT, ModularGroup.coe_T_zpow]; ring
      linarith
    have hb₁_lo : -a < q₁.2.1 := by linarith
    have hb₁_hi : q₁.2.1 ≤ a := by linarith
    have hD₁ : 0 < 4 * q₁.1 * q₁.2.2 - q₁.2.1 ^ 2 := by
      rw [quadDiscr_actQuad]; exact hD
    have hc₁_pos : 0 < q₁.2.2 := by
      rw [hq₁_a] at hD₁
      nlinarith [sq_nonneg q₁.2.1]
    by_cases hca : q₁.2.2 < a
    · -- Apply `S` to swap `(a, c₁)` into `(c₁, a)` with `0 < c₁ < a`
      let q₂ := actQuad ModularGroup.S q₁
      have hq₂_a : q₂.1 = q₁.2.2 := by
        simp [q₂, actQuad, actQuadMat, ModularGroup.S]
      have hlt_nat : q₂.1.toNat < a.toNat := by rw [hq₂_a]; omega
      have hD₂ : 0 < 4 * q₂.1 * q₂.2.2 - q₂.2.1 ^ 2 := by
        rw [quadDiscr_actQuad]; exact hD₁
      obtain ⟨g', hg'⟩ := ih q₂.1.toNat hlt_nat q₂ rfl (by rw [hq₂_a]; exact hc₁_pos) hD₂
      refine ⟨(gT * ModularGroup.S) * g', ?_⟩
      dsimp only at hg' ⊢
      rwa [actQuad_mul, actQuad_mul]
    · push Not at hca
      by_cases heq : a = q₁.2.2
      · by_cases hb0 : 0 ≤ q₁.2.1
        · refine ⟨gT, ?_⟩
          dsimp only
          change 0 < q₁.1 ∧ q₁.1 ≤ q₁.2.2 ∧ -q₁.1 < q₁.2.1 ∧ q₁.2.1 ≤ q₁.1 ∧
            (q₁.1 = q₁.2.2 → 0 ≤ q₁.2.1)
          rw [hq₁_a]
          exact ⟨ha, hca, hb₁_lo, hb₁_hi, fun _ => hb0⟩
        · -- `a = c₁` and `-a < b₁ < 0`: applying `S` sends `(a, b₁, a)` to `(a, -b₁, a)`
          push Not at hb0
          refine ⟨gT * ModularGroup.S, ?_⟩
          dsimp only
          rw [actQuad_mul]
          have hs_a : (actQuad ModularGroup.S q₁).1 = a := by
            simp [actQuad, actQuadMat, ModularGroup.S]; linarith
          have hs_b : (actQuad ModularGroup.S q₁).2.1 = -q₁.2.1 := by
            simp [actQuad, actQuadMat, ModularGroup.S]
          have hs_c : (actQuad ModularGroup.S q₁).2.2 = a := by
            simp [actQuad, actQuadMat, ModularGroup.S]; linarith [hq₁_a]
          rw [hs_a, hs_b, hs_c]
          refine ⟨ha, le_rfl, by linarith, by linarith, fun _ => by linarith⟩
      · refine ⟨gT, ?_⟩
        dsimp only
        change 0 < q₁.1 ∧ q₁.1 ≤ q₁.2.2 ∧ -q₁.1 < q₁.2.1 ∧ q₁.2.1 ≤ q₁.1 ∧
          (q₁.1 = q₁.2.2 → 0 ≤ q₁.2.1)
        rw [hq₁_a]
        exact ⟨ha, hca, hb₁_lo, hb₁_hi, fun h => False.elim (heq h)⟩

/-! ### Part 3: General Gauss-reduced cubic Finset (`p ∈ ℤ`) and `≤ 9` orbit bound -/

/-- Sign-unrestricted Gauss-reduced Hessian predicate on `(p, q₁, r₁, s) ∈ ℤ⁴`. -/
def IsGenHessianReduced (t : ℤ × ℤ × ℤ × ℤ) : Prop :=
  let h := hessianForm t
  0 < h.1 ∧ h.1 ≤ h.2.2 ∧ -h.1 < h.2.1 ∧ h.2.1 ≤ h.1 ∧
    (h.1 = h.2.2 → 0 ≤ h.2.1) ∧ 0 < hessianAbsDiscr t

instance decidablePred_isGenHessianReduced : DecidablePred IsGenHessianReduced := by
  intro t; unfold IsGenHessianReduced; infer_instance

/-- Finite enumeration of `p = 0` Gauss-reduced tuples `(0, q₁, r₁, s)` with `0 < D ≤ Y`. -/
def zeroPCubicFinset (Y : ℕ) : Finset (ℤ × ℤ × ℤ × ℤ) :=
  let Q := Finset.Icc (-(Y : ℤ)) (Y : ℤ)
  let R := Finset.Icc (-(Y : ℤ)) (Y : ℤ)
  let S := Finset.Icc (-((Y : ℤ) ^ 2)) ((Y : ℤ) ^ 2)
  ((Q ×ˢ (R ×ˢ S)).image fun x => ((0 : ℤ), x.1, x.2.1, x.2.2)).filter fun t =>
    IsGenHessianReduced t ∧ hessianAbsDiscr t ≤ (Y : ℤ)

theorem mem_zeroPCubicFinset_iff (Y : ℕ) (t : ℤ × ℤ × ℤ × ℤ) :
    t ∈ zeroPCubicFinset Y ↔
      t.1 = 0 ∧ IsGenHessianReduced t ∧ hessianAbsDiscr t ≤ (Y : ℤ) := by
  unfold zeroPCubicFinset
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨⟨q₁, r₁, s⟩, _, rfl⟩, hred, hD⟩
    exact ⟨rfl, hred, hD⟩
  · rintro ⟨hp0, hred, hD⟩
    rcases t with ⟨p, q₁, r₁, s⟩
    dsimp only at hp0
    subst hp0
    have ⟨ha_pos, ha_le_c, hb_lo, hb_hi, _, hD_pos⟩ := hred
    have ha_eq : (hessianForm (0, q₁, r₁, s)).1 = q₁ ^ 2 := by unfold hessianForm; ring
    have hb_eq : (hessianForm (0, q₁, r₁, s)).2.1 = q₁ * r₁ := by unfold hessianForm; ring
    have hc_eq : (hessianForm (0, q₁, r₁, s)).2.2 = r₁ ^ 2 - q₁ * s := by unfold hessianForm; ring
    have hD_eq : hessianAbsDiscr (0, q₁, r₁, s) = q₁ ^ 2 * (3 * r₁ ^ 2 - 4 * q₁ * s) := by
      unfold hessianAbsDiscr hessianForm; ring
    rw [ha_eq] at ha_pos ha_le_c hb_lo hb_hi
    rw [hb_eq] at hb_lo hb_hi
    rw [hc_eq] at ha_le_c
    rw [hD_eq] at hD_pos hD
    have h3q4 : 3 * q₁ ^ 4 ≤ (Y : ℤ) := by
      have h1 : 3 * (q₁ ^ 2) ^ 2 ≤ q₁ ^ 2 * (3 * r₁ ^ 2 - 4 * q₁ * s) := by
        have hqr : (q₁ * r₁) ^ 2 ≤ (q₁ ^ 2) ^ 2 := by nlinarith
        have hqc : (q₁ ^ 2) ^ 2 ≤ q₁ ^ 2 * (r₁ ^ 2 - q₁ * s) := by nlinarith
        nlinarith
      nlinarith
    have hY1 : (1 : ℤ) ≤ (Y : ℤ) := by nlinarith
    have hq_abs : |q₁| ≤ (Y : ℤ) := by
      have hq2_le : q₁ ^ 2 ≤ (Y : ℤ) := by nlinarith [sq_nonneg (q₁ ^ 2 - 1)]
      have hY_le_Y2 : q₁ ^ 2 ≤ (Y : ℤ) ^ 2 := by nlinarith
      exact (abs_le_of_sq_le_sq' hY_le_Y2 (by omega)).2 |> fun h =>
        abs_le.mpr ⟨(abs_le_of_sq_le_sq' hY_le_Y2 (by omega)).1, h⟩
    have hq1_ge1 : 1 ≤ |q₁| := by
      have : q₁ ≠ 0 := by intro h0; rw [h0] at ha_pos; norm_num at ha_pos
      exact Int.one_le_abs this
    have hr_abs : |r₁| ≤ |q₁| := by
      have h1 : |q₁ * r₁| ≤ q₁ ^ 2 := abs_le.mpr ⟨by linarith, hb_hi⟩
      rw [abs_mul, ← sq_abs] at h1
      nlinarith
    have hr_Y : |r₁| ≤ (Y : ℤ) := le_trans hr_abs hq_abs
    have hs_Y2 : |s| ≤ (Y : ℤ) ^ 2 := by
      have h_inner_pos : 1 ≤ 3 * r₁ ^ 2 - 4 * q₁ * s := by nlinarith
      have h_inner_le : 3 * r₁ ^ 2 - 4 * q₁ * s ≤ (Y : ℤ) := by nlinarith
      have hr2_le : r₁ ^ 2 ≤ (Y : ℤ) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hr_Y 2
      have h4qs_abs : |4 * q₁ * s| ≤ 4 * (Y : ℤ) ^ 2 := by
        rw [abs_le]
        constructor <;> nlinarith
      have h4q_ge : 4 ≤ |4 * q₁| := by
        rw [abs_mul, show |(4 : ℤ)| = 4 from rfl]; linarith
      rw [abs_mul] at h4qs_abs
      nlinarith [abs_nonneg s]
    refine ⟨⟨(q₁, r₁, s), ?_, rfl⟩, hred, by rw [hD_eq]; exact hD⟩
    simp only [Finset.mem_product, Finset.mem_Icc]
    exact ⟨abs_le.mp hq_abs, abs_le.mp hr_Y, abs_le.mp hs_Y2⟩

private theorem card_zeroPCubicFinset_le (Y : ℕ) :
    ((zeroPCubicFinset Y).card : ℝ) ≤ 18 * (Y : ℝ) := by
  by_cases hY : 1 ≤ Y
  · have hY_pos : (0 : ℝ) < (Y : ℝ) := by positivity
    let Q_max : ℕ := Nat.floor (Real.sqrt (Y : ℝ))
    have hQ_le : (Q_max : ℝ) ≤ Real.sqrt (Y : ℝ) := Nat.floor_le (Real.sqrt_nonneg _)
    let QR_set : Finset (Σ _k : ℕ, Bool × ℤ) :=
      (Finset.Icc 1 Q_max).sigma fun k =>
        (Finset.univ : Finset Bool) ×ˢ Finset.Icc (-(k : ℤ)) (k : ℤ)
    let key0 : ℤ × ℤ × ℤ × ℤ → Σ _k : ℕ, Bool × ℤ := fun t =>
      ⟨t.2.1.natAbs, (decide (0 ≤ t.2.1), t.2.2.1)⟩
    let Z0 := zeroPCubicFinset Y
    have hkey_mem : ∀ t ∈ Z0, key0 t ∈ QR_set := by
      intro t ht
      obtain ⟨hp0, hred, hD⟩ := (mem_zeroPCubicFinset_iff Y t).mp ht
      rcases t with ⟨p, q₁, r₁, s⟩
      dsimp only at hp0; subst hp0
      obtain ⟨ha_pos, ha_le_c, hb_lo, hb_hi, _, hD_pos⟩ := hred
      have ha_eq : (hessianForm (0, q₁, r₁, s)).1 = q₁ ^ 2 := by unfold hessianForm; ring
      have hb_eq : (hessianForm (0, q₁, r₁, s)).2.1 = q₁ * r₁ := by unfold hessianForm; ring
      have hc_eq : (hessianForm (0, q₁, r₁, s)).2.2 = r₁ ^ 2 - q₁ * s := by unfold hessianForm; ring
      have hD_eq : hessianAbsDiscr (0, q₁, r₁, s) = q₁ ^ 2 * (3 * r₁ ^ 2 - 4 * q₁ * s) := by
        unfold hessianAbsDiscr hessianForm; ring
      rw [ha_eq] at ha_pos ha_le_c hb_lo hb_hi
      rw [hb_eq] at hb_lo hb_hi
      rw [hc_eq] at ha_le_c
      rw [hD_eq] at hD_pos hD
      have hq_ne : q₁ ≠ 0 := by intro h0; rw [h0] at ha_pos; norm_num at ha_pos
      have hk1 : 1 ≤ q₁.natAbs := Int.natAbs_pos.mpr hq_ne
      have hq2_le : q₁ ^ 2 ≤ (Y : ℤ) := by
        have h1 : 3 * (q₁ ^ 2) ^ 2 ≤ q₁ ^ 2 * (3 * r₁ ^ 2 - 4 * q₁ * s) := by
          have hqr : (q₁ * r₁) ^ 2 ≤ (q₁ ^ 2) ^ 2 := by nlinarith
          have hqc : (q₁ ^ 2) ^ 2 ≤ q₁ ^ 2 * (r₁ ^ 2 - q₁ * s) := by nlinarith
          nlinarith
        nlinarith [sq_nonneg (q₁ ^ 2 - 1)]
      have hk_le : q₁.natAbs ≤ Q_max := by
        apply Nat.le_floor
        have hsq : ((q₁.natAbs : ℝ)) ^ 2 ≤ (Y : ℝ) := by
          have : ((q₁.natAbs : ℤ)) ^ 2 = q₁ ^ 2 := Int.natAbs_pow_two q₁
          have hZ : ((q₁.natAbs : ℤ)) ^ 2 ≤ (Y : ℤ) := by linarith
          exact_mod_cast hZ
        calc (q₁.natAbs : ℝ) = Real.sqrt ((q₁.natAbs : ℝ) ^ 2) :=
              (Real.sqrt_sq (Nat.cast_nonneg _)).symm
          _ ≤ Real.sqrt (Y : ℝ) := Real.sqrt_le_sqrt hsq
      have hr_abs : |r₁| ≤ (q₁.natAbs : ℤ) := by
        have h1 : |q₁ * r₁| ≤ q₁ ^ 2 := abs_le.mpr ⟨by linarith, hb_hi⟩
        rw [abs_mul, ← sq_abs] at h1
        have hnat : (q₁.natAbs : ℤ) = |q₁| := Int.natCast_natAbs q₁
        rw [hnat]
        nlinarith [abs_nonneg q₁, abs_nonneg r₁]
      simp only [QR_set, key0, Finset.mem_sigma, Finset.mem_product, Finset.mem_Icc,
        Finset.mem_univ, true_and]
      exact ⟨⟨hk1, hk_le⟩, abs_le.mp hr_abs⟩
    have hfib_le : ∀ idx ∈ QR_set,
        (((Z0.filter (fun t => key0 t = idx)).card : ℕ) : ℝ) ≤
          (Y : ℝ) / (idx.1 : ℝ) ^ 3 + 1 := by
      rintro ⟨k, ⟨sgn, r₁⟩⟩ hidx
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_sigma.mp hidx).1).1
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      let q_val : ℤ := if sgn then (k : ℤ) else -(k : ℤ)
      let Fib := Z0.filter (fun t => key0 t = ⟨k, (sgn, r₁)⟩)
      have hFib_coords : ∀ t ∈ Fib, t.1 = 0 ∧ t.2.1 = q_val ∧ t.2.2.1 = r₁ := by
        intro t ht
        obtain ⟨htZ, hk_eq⟩ := Finset.mem_filter.mp ht
        have hp0 := ((mem_zeroPCubicFinset_iff Y t).mp htZ).1
        dsimp only [key0] at hk_eq
        have hk_fst : t.2.1.natAbs = k := congr_arg Sigma.fst hk_eq
        have hk_snd : (decide (0 ≤ t.2.1), t.2.2.1) = (sgn, r₁) := by
          cases hk_fst
          exact eq_of_heq (Sigma.mk.inj_iff.mp hk_eq).2
        have hsgn_eq : decide (0 ≤ t.2.1) = sgn := congr_arg Prod.fst hk_snd
        have hr_eq : t.2.2.1 = r₁ := congr_arg Prod.snd hk_snd
        have hq_eq : t.2.1 = q_val := by
          dsimp [q_val]
          rw [← hsgn_eq, ← hk_fst]
          by_cases h0 : 0 ≤ t.2.1
          · simp only [decide_eq_true h0, ↓reduceIte]
            exact (Int.ofNat_natAbs_of_nonneg h0).symm
          · simp only [decide_eq_false h0, Bool.false_eq_true, ↓reduceIte]
            push Not at h0
            have := Int.ofNat_natAbs_of_nonpos h0.le
            omega
        exact ⟨hp0, hq_eq, hr_eq⟩
      have hinj_s : Set.InjOn (fun t : ℤ × ℤ × ℤ × ℤ => t.2.2.2) (Fib : Set _) := by
        intro t₁ h₁ t₂ h₂ hs_eq
        obtain ⟨hp₁, hq₁, hr₁⟩ := hFib_coords t₁ h₁
        obtain ⟨hp₂, hq₂, hr₂⟩ := hFib_coords t₂ h₂
        rcases t₁ with ⟨a₁, b₁, c₁, d₁⟩
        rcases t₂ with ⟨a₂, b₂, c₂, d₂⟩
        dsimp only at *
        rw [hp₁, hp₂, hq₁, hq₂, hr₁, hr₂, hs_eq]
      rw [← Finset.card_image_of_injOn hinj_s]
      -- In both signs `q_val = ±k`, `s` lies in an interval of width `(Y / k^2) / (4 k)`
      have hq_abs_R : |(q_val : ℝ)| = (k : ℝ) := by
        dsimp [q_val]
        cases sgn
        · simp only [Bool.false_eq_true, ↓reduceIte]
          push_cast; rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg k)]
        · simp only [↓reduceIte]
          push_cast; rw [abs_of_nonneg (Nat.cast_nonneg k)]
      set α_s : ℝ := if sgn then (3 * (r₁ : ℝ) ^ 2 - (Y : ℝ) / (k : ℝ) ^ 2) / (4 * (k : ℝ))
                     else -(3 * (r₁ : ℝ) ^ 2) / (4 * (k : ℝ))
      set β_s : ℝ := if sgn then (3 * (r₁ : ℝ) ^ 2) / (4 * (k : ℝ))
                     else ((Y : ℝ) / (k : ℝ) ^ 2 - 3 * (r₁ : ℝ) ^ 2) / (4 * (k : ℝ))
      have hdiff_s : β_s - α_s = (Y : ℝ) / (4 * (k : ℝ) ^ 3) := by
        dsimp [α_s, β_s]
        split_ifs <;> (field_simp [hk_pos.ne']; ring)
      have hαβ : α_s ≤ β_s := by
        have : 0 ≤ β_s - α_s := by rw [hdiff_s]; positivity
        linarith
      have hcm := card_mod_in_real_Icc_le (m := 1) le_rfl hαβ
        (Fib.image (fun t => t.2.2.2))
        (fun s hs => by
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
          obtain ⟨hp0, hq0, hr0⟩ := hFib_coords t ht
          obtain ⟨_, hred, hD⟩ := (mem_zeroPCubicFinset_iff Y t).mp (Finset.mem_filter.mp ht).1
          rcases t with ⟨p', q', r', s'⟩
          dsimp only at hp0 hq0 hr0 ⊢
          cases hp0; cases hq0; cases hr0
          have hD_pos : 0 < hessianAbsDiscr (0, q_val, r₁, s') := hred.2.2.2.2.2
          have hD_eq : hessianAbsDiscr (0, q_val, r₁, s') =
              q_val ^ 2 * (3 * r₁ ^ 2 - 4 * q_val * s') := by
            unfold hessianAbsDiscr hessianForm; ring
          rw [hD_eq] at hD_pos hD
          have hq2_eq : (q_val : ℝ) ^ 2 = (k : ℝ) ^ 2 := by
            rw [← sq_abs, hq_abs_R]
          have h_lo_R : 0 ≤ 3 * (r₁ : ℝ) ^ 2 - 4 * (q_val : ℝ) * (s' : ℝ) := by
            have hq2_pos_Z : 0 < q_val ^ 2 := by
              have : (0 : ℝ) < (q_val : ℝ) ^ 2 := by rw [hq2_eq]; positivity
              exact_mod_cast this
            have : 0 < 3 * r₁ ^ 2 - 4 * q_val * s' := by nlinarith
            exact_mod_cast this.le
          have h_hi_R : 3 * (r₁ : ℝ) ^ 2 - 4 * (q_val : ℝ) * (s' : ℝ) ≤ (Y : ℝ) / (k : ℝ) ^ 2 := by
            rw [le_div_iff₀ (sq_pos_of_pos hk_pos), ← hq2_eq, mul_comm]
            exact_mod_cast hD
          dsimp [α_s, β_s, q_val] at h_lo_R h_hi_R ⊢
          cases sgn
          · simp only [Bool.false_eq_true, ↓reduceIte] at h_lo_R h_hi_R ⊢
            push_cast at h_lo_R h_hi_R
            constructor
            · rw [div_le_iff₀ (by positivity)]; linarith
            · rw [le_div_iff₀ (by positivity)]; linarith
          · simp only [↓reduceIte] at h_lo_R h_hi_R ⊢
            push_cast at h_lo_R h_hi_R
            constructor
            · rw [div_le_iff₀ (by positivity)]; linarith
            · rw [le_div_iff₀ (by positivity)]; linarith)
        (fun _ _ _ _ => one_dvd _)
      simp only [Nat.cast_one, div_one, hdiff_s] at hcm
      have h4_le : (Y : ℝ) / (4 * (k : ℝ) ^ 3) ≤ (Y : ℝ) / (k : ℝ) ^ 3 :=
        div_le_div_of_nonneg_left hY_pos.le (pow_pos hk_pos 3) (by nlinarith [pow_pos hk_pos 3])
      linarith
    -- Sum `hfib_le` over `QR_set`
    have hZ0_card : Z0.card = ∑ idx ∈ Z0.image key0, (Z0.filter (fun t => key0 t = idx)).card :=
      Finset.card_eq_sum_card_image key0 Z0
    have hZ0_sub : Z0.image key0 ⊆ QR_set := by
      intro idx hidx
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hidx
      exact hkey_mem t ht
    have hZ0_le : (Z0.card : ℝ) ≤ ∑ idx ∈ QR_set, ((Y : ℝ) / (idx.1 : ℝ) ^ 3 + 1) := by
      rw [hZ0_card, Nat.cast_sum]
      calc (∑ idx ∈ Z0.image key0, ((Z0.filter (fun t => key0 t = idx)).card : ℝ))
          ≤ ∑ idx ∈ QR_set, ((Z0.filter (fun t => key0 t = idx)).card : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hZ0_sub (fun _ _ _ => Nat.cast_nonneg _)
        _ ≤ ∑ idx ∈ QR_set, ((Y : ℝ) / (idx.1 : ℝ) ^ 3 + 1) := Finset.sum_le_sum hfib_le
    dsimp only [QR_set] at hZ0_le
    rw [Finset.sum_sigma] at hZ0_le
    have hinner : ∀ k ∈ Finset.Icc 1 Q_max,
        (∑ _br ∈ (Finset.univ : Finset Bool) ×ˢ Finset.Icc (-(k : ℤ)) (k : ℤ),
          ((Y : ℝ) / (k : ℝ) ^ 3 + 1)) ≤
        6 * (Y : ℝ) * ((1 : ℝ) / (k : ℝ) ^ 2) + 6 * (k : ℝ) := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Finset.card_univ,
        Fintype.card_bool, Int.card_Icc]
      have hcard6 : ((2 * ((k : ℤ) + 1 - -(k : ℤ)).toNat : ℕ) : ℝ) ≤ 6 * (k : ℝ) := by
        have : ((k : ℤ) + 1 - -(k : ℤ)).toNat = 2 * k + 1 := by omega
        rw [this]; push_cast
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        linarith
      calc ((2 * ((k : ℤ) + 1 - -(k : ℤ)).toNat : ℕ) : ℝ) * ((Y : ℝ) / (k : ℝ) ^ 3 + 1)
          ≤ (6 * (k : ℝ)) * ((Y : ℝ) / (k : ℝ) ^ 3 + 1) :=
            mul_le_mul_of_nonneg_right hcard6 (by positivity)
        _ = 6 * (Y : ℝ) * ((1 : ℝ) / (k : ℝ) ^ 2) + 6 * (k : ℝ) := by
            field_simp [hk_pos.ne']
    have hsum_k1 : (∑ k ∈ Finset.Icc 1 Q_max, ((1 : ℝ) / (k : ℝ) ^ 2)) ≤ 2 := by
      by_cases hQ1 : 1 ≤ Q_max
      · have hsp : Finset.Icc 1 Q_max = insert 1 (Finset.Icc 2 Q_max) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsp, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
        have htail := sum_tail_inv_sq_le (K := 1) le_rfl Q_max
        norm_num at htail ⊢
        linarith
      · have hemp : Finset.Icc 1 Q_max = ∅ := Finset.Icc_eq_empty (by omega)
        rw [hemp, Finset.sum_empty]; norm_num
    have hsum_k2 : (∑ k ∈ Finset.Icc 1 Q_max, (k : ℝ)) ≤ (Y : ℝ) := by
      calc (∑ k ∈ Finset.Icc 1 Q_max, (k : ℝ))
          ≤ ∑ _k ∈ Finset.Icc 1 Q_max, (Q_max : ℝ) :=
            Finset.sum_le_sum fun k hk => by exact_mod_cast (Finset.mem_Icc.mp hk).2
        _ = ((Finset.Icc 1 Q_max).card : ℝ) * (Q_max : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Q_max : ℝ) ^ 2 := by
            have hc : ((Finset.Icc 1 Q_max).card : ℝ) ≤ (Q_max : ℝ) := by
              have : (Finset.Icc 1 Q_max).card ≤ Q_max := by rw [Nat.card_Icc]; omega
              exact_mod_cast this
            rw [sq]; exact mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)
        _ ≤ (Real.sqrt (Y : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hQ_le 2
        _ = (Y : ℝ) := Real.sq_sqrt hY_pos.le
    have htot : (∑ k ∈ Finset.Icc 1 Q_max, (6 * (Y : ℝ) * ((1 : ℝ) / (k : ℝ) ^ 2) + 6 * (k : ℝ))) ≤
        18 * (Y : ℝ) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have h1 : (6 * (Y : ℝ)) * (∑ k ∈ Finset.Icc 1 Q_max, (1 : ℝ) / (k : ℝ) ^ 2) ≤
          (6 * (Y : ℝ)) * 2 := mul_le_mul_of_nonneg_left hsum_k1 (by positivity)
      linarith
    exact le_trans hZ0_le (le_trans (Finset.sum_le_sum hinner) htot)
  · have hY0 : Y = 0 := by omega
    subst hY0
    have hemp : (zeroPCubicFinset 0).card = 0 := by
      apply Finset.card_eq_zero.mpr
      ext t
      constructor
      · intro ht
        obtain ⟨_, hred, hle⟩ := (mem_zeroPCubicFinset_iff 0 t).mp ht
        have := hred.2.2.2.2.2
        omega
      · intro ht; cases ht
    simp [hemp]

/-- Negation of a cubic tuple `(p, q₁, r₁, s) ↦ (-p, -q₁, -r₁, -s)`. -/
def negCubicTuple (t : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  (-t.1, -t.2.1, -t.2.2.1, -t.2.2.2)

/-- Complete finite enumeration of all Gauss-reduced cubic tuples `(p, q₁, r₁, s) ∈ ℤ⁴` (`p ∈ ℤ`
of any sign) with `0 < hessianAbsDiscr t ≤ Y`. -/
def genReducedCubicFinset (Y : ℕ) : Finset (ℤ × ℤ × ℤ × ℤ) :=
  posHessianBoxFinset Y ∪ (posHessianBoxFinset Y).image negCubicTuple ∪ zeroPCubicFinset Y

theorem mem_genReducedCubicFinset_iff (Y : ℕ) (t : ℤ × ℤ × ℤ × ℤ) :
    t ∈ genReducedCubicFinset Y ↔
      IsGenHessianReduced t ∧ hessianAbsDiscr t ≤ (Y : ℤ) := by
  unfold genReducedCubicFinset
  simp only [Finset.mem_union, Finset.mem_image, mem_posHessianBoxFinset_iff,
    mem_zeroPCubicFinset_iff]
  constructor
  · rintro ((⟨hred, hD⟩ | ⟨t', ⟨hred', hD'⟩, rfl⟩) | ⟨_, hred, hD⟩)
    · exact ⟨hred.2, hD⟩
    · have hh : hessianForm (negCubicTuple t') = hessianForm t' := hessianForm_neg t'
      have hd : hessianAbsDiscr (negCubicTuple t') = hessianAbsDiscr t' := by
        unfold hessianAbsDiscr; rw [hh]
      unfold IsGenHessianReduced; rw [hh, hd]
      exact ⟨hred'.2, hD'⟩
    · exact ⟨hred, hD⟩
  · rintro ⟨hred, hD⟩
    rcases lt_trichotomy t.1 0 with hneg | hzero | hpos
    · left; right
      refine ⟨negCubicTuple t, ?_, ?_⟩
      · have hh : hessianForm (negCubicTuple t) = hessianForm t := hessianForm_neg t
        have hd : hessianAbsDiscr (negCubicTuple t) = hessianAbsDiscr t := by
          unfold hessianAbsDiscr; rw [hh]
        refine ⟨⟨by dsimp [negCubicTuple]; omega, ?_⟩, by rw [hd]; exact hD⟩
        change IsGenHessianReduced (negCubicTuple t)
        unfold IsGenHessianReduced; rw [hh, hd]; exact hred
      · rcases t with ⟨p, q₁, r₁, s⟩
        dsimp [negCubicTuple]; simp
    · right
      exact ⟨hzero, hred, hD⟩
    · left; left
      exact ⟨⟨hpos, hred⟩, hD⟩

/-- **Global `O(Y)` bound on all Gauss-reduced binary cubic forms (`p ∈ ℤ`)**:
`#(genReducedCubicFinset Y) ≤ 5260 * Y` for every `Y : ℕ`. -/
theorem card_genReducedCubicFinset_le (Y : ℕ) :
    ((genReducedCubicFinset Y).card : ℝ) ≤ 5260 * (Y : ℝ) := by
  unfold genReducedCubicFinset
  have hc1 : ((posHessianBoxFinset Y ∪ (posHessianBoxFinset Y).image negCubicTuple ∪
      zeroPCubicFinset Y).card : ℕ) ≤
      (posHessianBoxFinset Y).card + (posHessianBoxFinset Y).card +
        (zeroPCubicFinset Y).card := by
    calc (posHessianBoxFinset Y ∪ (posHessianBoxFinset Y).image negCubicTuple ∪
            zeroPCubicFinset Y).card
        ≤ (posHessianBoxFinset Y ∪ (posHessianBoxFinset Y).image negCubicTuple).card +
            (zeroPCubicFinset Y).card := Finset.card_union_le _ _
      _ ≤ (posHessianBoxFinset Y).card + ((posHessianBoxFinset Y).image negCubicTuple).card +
            (zeroPCubicFinset Y).card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ (posHessianBoxFinset Y).card + (posHessianBoxFinset Y).card +
            (zeroPCubicFinset Y).card :=
          Nat.add_le_add_right (Nat.add_le_add_left Finset.card_image_le _) _
  have hcR : (((posHessianBoxFinset Y ∪ (posHessianBoxFinset Y).image negCubicTuple ∪
      zeroPCubicFinset Y).card : ℕ) : ℝ) ≤
      ((posHessianBoxFinset Y).card : ℝ) + ((posHessianBoxFinset Y).card : ℝ) +
        ((zeroPCubicFinset Y).card : ℝ) := by exact_mod_cast hc1
  have hb := card_posHessianBoxFinset_le Y
  have hz := card_zeroPCubicFinset_le Y
  have hY_nn : (0 : ℝ) ≤ (Y : ℝ) := Nat.cast_nonneg Y
  linarith

/-- **Uniform `≤ 9` orbit bound on `posHessianBoxFinset X`**: every `SL₂(ℤ)`-orbit of binary cubic
forms intersects `posHessianBoxFinset X` in at most `9` tuples. -/
theorem card_sl2z_orbit_posHessianBox_le (X : ℕ) (t₀ : ℤ × ℤ × ℤ × ℤ)
    (Orb : Finset (ℤ × ℤ × ℤ × ℤ)) (hsub : Orb ⊆ posHessianBoxFinset X)
    (horb : ∀ t ∈ Orb, ∃ g : SL(2, ℤ), actCubic g t₀ = t) :
    Orb.card ≤ 9 := by
  classical
  by_cases hne : Orb.Nonempty
  · obtain ⟨t₁_raw, ht₁_mem, ht₁_max⟩ :=
      Finset.exists_max_image Orb (fun t => (hessianForm t).1) hne
    have ht₁B : t₁_raw ∈ posHessianBoxFinset X := hsub ht₁_mem
    obtain ⟨g₁, rfl⟩ := horb t₁_raw ht₁_mem
    set t₁ := actCubic g₁ t₀
    have htrans : ∀ t ∈ Orb, ∃ g : SL(2, ℤ), actCubic g t₁ = t := by
      intro t ht
      obtain ⟨g₂, rfl⟩ := horb t ht
      refine ⟨g₁⁻¹ * g₂, ?_⟩
      rw [actCubic_mul, actCubic_inv_cancel]
    let gOf : (t : ℤ × ℤ × ℤ × ℤ) → t ∈ Orb → SL(2, ℤ) := fun t ht => Classical.choose (htrans t ht)
    have hgOf_spec : ∀ t (ht : t ∈ Orb), actCubic (gOf t ht) t₁ = t :=
      fun t ht => Classical.choose_spec (htrans t ht)
    let colOf : ℤ × ℤ × ℤ × ℤ → ℤ × ℤ := fun t =>
      if ht : t ∈ Orb then ((gOf t ht).1 0 0, (gOf t ht).1 1 0) else (0, 0)
    -- 1. Every `t ∈ Orb` maps into `{-1, 0, 1} × {-1, 0, 1}`
    have hcol_mem : Orb.image colOf ⊆ Finset.Icc (-1 : ℤ) 1 ×ˢ Finset.Icc (-1 : ℤ) 1 := by
      intro uw huw
      obtain ⟨t₂, ht₂, rfl⟩ := Finset.mem_image.mp huw
      dsimp only [colOf]
      simp only [ht₂, ↓reduceDIte]
      set g := gOf t₂ ht₂
      have hg_eq : actCubic g t₁ = t₂ := hgOf_spec t₂ ht₂
      have hr₁ := (mem_posHessianBoxFinset_iff X t₁).mp ht₁B |>.1
      have hr₂ := (mem_posHessianBoxFinset_iff X t₂).mp (hsub ht₂) |>.1
      have ha_le : (hessianForm t₂).1 ≤ (hessianForm t₁).1 := ht₁_max t₂ ht₂
      set a₁ := (hessianForm t₁).1
      set b₁ := (hessianForm t₁).2.1
      set c₁ := (hessianForm t₁).2.2
      have ha₁_pos : 1 ≤ a₁ := hr₁.2.1
      have hb₁_lo : -a₁ < b₁ := hr₁.2.2.2.1
      have hb₁_hi : b₁ ≤ a₁ := hr₁.2.2.2.2.1
      have h3a₁ : 3 * a₁ ^ 2 ≤ 4 * a₁ * c₁ - b₁ ^ 2 := three_mul_a_sq_le_hessianAbsDiscr hr₁
      have ha₂_eq : (hessianForm t₂).1 =
          a₁ * (g.1 0 0) ^ 2 + b₁ * (g.1 0 0) * (g.1 1 0) + c₁ * (g.1 1 0) ^ 2 := by
        rw [← hg_eq, hessianForm_actCubic]; rfl
      have hid : 4 * a₁ * (hessianForm t₂).1 =
          (2 * a₁ * (g.1 0 0) + b₁ * (g.1 1 0)) ^ 2 + (4 * a₁ * c₁ - b₁ ^ 2) * (g.1 1 0) ^ 2 := by
        rw [ha₂_eq]; ring
      have hineq : (2 * a₁ * (g.1 0 0) + b₁ * (g.1 1 0)) ^ 2 +
          3 * a₁ ^ 2 * (g.1 1 0) ^ 2 ≤ 4 * a₁ ^ 2 := by
        have h1 : (3 * a₁ ^ 2) * (g.1 1 0) ^ 2 ≤ (4 * a₁ * c₁ - b₁ ^ 2) * (g.1 1 0) ^ 2 :=
          mul_le_mul_of_nonneg_right h3a₁ (sq_nonneg _)
        have h2 : 4 * a₁ * (hessianForm t₂).1 ≤ 4 * a₁ ^ 2 := by nlinarith
        linarith
      have hw_sq : (g.1 1 0) ^ 2 ≤ 1 := by
        have : 3 * (g.1 1 0) ^ 2 ≤ 4 := by
          have : a₁ ^ 2 * (3 * (g.1 1 0) ^ 2) ≤ a₁ ^ 2 * 4 := by
            nlinarith [sq_nonneg (2 * a₁ * (g.1 0 0) + b₁ * (g.1 1 0))]
          exact le_of_mul_le_mul_left this (by positivity)
        nlinarith
      have hw_bounds : -1 ≤ g.1 1 0 ∧ g.1 1 0 ≤ 1 := abs_le_of_sq_le_sq' (by linarith) zero_le_one
      have hu_bounds : -1 ≤ g.1 0 0 ∧ g.1 0 0 ≤ 1 := by
        have hw_cases : g.1 1 0 = -1 ∨ g.1 1 0 = 0 ∨ g.1 1 0 = 1 := by omega
        rcases hw_cases with hw1 | hw0 | hw1
        · rw [hw1] at hineq
          have hsq : (2 * a₁ * (g.1 0 0) - b₁) ^ 2 ≤ a₁ ^ 2 := by nlinarith
          have habs := abs_le_of_sq_le_sq' hsq (by omega)
          constructor <;> nlinarith
        · rw [hw0] at hineq
          have hsq : (g.1 0 0) ^ 2 ≤ 1 := by
            have : (4 * a₁ ^ 2) * (g.1 0 0) ^ 2 ≤ (4 * a₁ ^ 2) * 1 := by nlinarith
            exact le_of_mul_le_mul_left this (by positivity)
          exact abs_le_of_sq_le_sq' (by linarith) zero_le_one
        · rw [hw1] at hineq
          have hsq : (2 * a₁ * (g.1 0 0) + b₁) ^ 2 ≤ a₁ ^ 2 := by nlinarith
          have habs := abs_le_of_sq_le_sq' hsq (by omega)
          constructor <;> nlinarith
      simp only [Finset.mem_product, Finset.mem_Icc]
      exact ⟨hu_bounds, hw_bounds⟩
    -- 2. `colOf` is injective on `Orb`
    have hinj : Set.InjOn colOf (Orb : Set _) := by
      intro t₂ ht₂_set t₂' ht₂'_set hcol
      have ht₂ : t₂ ∈ Orb := Finset.mem_coe.mp ht₂_set
      have ht₂' : t₂' ∈ Orb := Finset.mem_coe.mp ht₂'_set
      dsimp only [colOf] at hcol
      simp only [ht₂, ht₂', ↓reduceDIte] at hcol
      set g := gOf t₂ ht₂
      set g' := gOf t₂' ht₂'
      have hu_eq : g.1 0 0 = g'.1 0 0 := congr_arg Prod.fst hcol
      have hw_eq : g.1 1 0 = g'.1 1 0 := congr_arg Prod.snd hcol
      let k : ℤ := g.1 1 1 * g'.1 0 1 - g.1 0 1 * g'.1 1 1
      have hmul_T : g⁻¹ * g' = ModularGroup.T ^ k := by
        have hd1 := sl2z_det_eq g
        have hd2 := sl2z_det_eq g'
        rw [← hu_eq, ← hw_eq] at hd2
        apply Subtype.ext
        rw [ModularGroup.coe_T_zpow, Matrix.SpecialLinearGroup.coe_mul,
          Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, k] <;>
          (try rw [← hu_eq]) <;> (try rw [← hw_eq]) <;> linarith
      have ht₂_eq : t₂' = actCubic (ModularGroup.T ^ k) t₂ := by
        calc t₂' = actCubic g' t₁ := (hgOf_spec t₂' ht₂').symm
          _ = actCubic g' (actCubic g⁻¹ t₂) := by
              rw [← hgOf_spec t₂ ht₂, actCubic_inv_cancel]
          _ = actCubic (g⁻¹ * g') t₂ := (actCubic_mul g⁻¹ g' t₂).symm
          _ = actCubic (ModularGroup.T ^ k) t₂ := by rw [hmul_T]
      have hr₂ := (mem_posHessianBoxFinset_iff X t₂).mp (hsub ht₂) |>.1
      have hr₂' := (mem_posHessianBoxFinset_iff X t₂').mp (hsub ht₂') |>.1
      set a₂ := (hessianForm t₂).1
      set b₂ := (hessianForm t₂).2.1
      have ha₂_pos : 1 ≤ a₂ := hr₂.2.1
      have hb₂_bounds : -a₂ < b₂ ∧ b₂ ≤ a₂ := ⟨hr₂.2.2.2.1, hr₂.2.2.2.2.1⟩
      have ha₂'_eq : (hessianForm t₂').1 = a₂ := by
        rw [ht₂_eq, hessianForm_actCubic]
        simp [actQuad, actQuadMat, ModularGroup.coe_T_zpow, a₂]
      have hb₂'_eq : (hessianForm t₂').2.1 = b₂ + 2 * a₂ * k := by
        rw [ht₂_eq, hessianForm_actCubic]
        simp [actQuad, actQuadMat, ModularGroup.coe_T_zpow, a₂, b₂]; ring
      have hb₂'_bounds : -a₂ < b₂ + 2 * a₂ * k ∧ b₂ + 2 * a₂ * k ≤ a₂ := by
        have h1 := hr₂'.2.2.2.1
        have h2 := hr₂'.2.2.2.2.1
        rw [ha₂'_eq, hb₂'_eq] at h1 h2
        exact ⟨h1, h2⟩
      have hk0 : k = 0 := by nlinarith
      rw [ht₂_eq, hk0, zpow_zero, actCubic_one]
    calc Orb.card = (Orb.image colOf).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.Icc (-1 : ℤ) 1 ×ˢ Finset.Icc (-1 : ℤ) 1).card := Finset.card_le_card hcol_mem
      _ = 9 := by rw [Finset.card_product, Int.card_Icc]; norm_num
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    omega

/-! ### Part 4: Davenport `SL₂(ℤ)` Type-II reduction (`card_typeII_le`) -/

/-- Type-II squareful tuples in `posHessianBoxFinset X` at prime `l`: `l^2 ∣ D(t)` while
`hessianForm t ≢ (0, 0, 0) (mod l)`. -/
def typeIIFinset (l X : ℕ) : Finset (ℤ × ℤ × ℤ × ℤ) :=
  (posHessianBoxFinset X).filter fun t =>
    (l : ℤ) ^ 2 ∣ hessianAbsDiscr t ∧
      ¬ ((l : ℤ) ∣ (hessianForm t).1 ∧ (l : ℤ) ∣ (hessianForm t).2.1 ∧
         (l : ℤ) ∣ (hessianForm t).2.2)

private def scaleCubicTuple (m : ℤ) (t : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  (m * t.1, m * t.2.1, m * t.2.2.1, m * t.2.2.2)

private def divCubicTuple (m : ℤ) (t : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  (t.1 / m, t.2.1 / m, t.2.2.1 / m, t.2.2.2 / m)

private theorem actCubicMat_scale (u v w z m : ℤ) (t : ℤ × ℤ × ℤ × ℤ) :
    actCubicMat u v w z (scaleCubicTuple m t) =
      scaleCubicTuple m (actCubicMat u v w z t) := by
  rcases t with ⟨p, q₁, r₁, s⟩
  unfold actCubicMat scaleCubicTuple
  dsimp only
  refine Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))

private theorem divCubicTuple_scaleCubicTuple {m : ℤ} (hm : m ≠ 0) (t : ℤ × ℤ × ℤ × ℤ) :
    divCubicTuple m (scaleCubicTuple m t) = t := by
  rcases t with ⟨p, q₁, r₁, s⟩
  unfold divCubicTuple scaleCubicTuple
  dsimp only
  simp [Int.mul_ediv_cancel_left _ hm]

/-- Matrix representative `δ_c * diag(l, 1)` for a projective coset `c ∈ {∞} ∪ 𝔽_l`
(`Option (Fin l)`), and the corresponding rescaled candidate tuple `(1 / l) • actCubicMat ... r`. -/
private def cosetRawTuple (l : ℕ) (r : ℤ × ℤ × ℤ × ℤ) (c : Option (Fin l)) :
    ℤ × ℤ × ℤ × ℤ :=
  match c with
  | none => actCubicMat (l : ℤ) 0 0 1 r
  | some j => actCubicMat 0 (-1) (l : ℤ) (j.val : ℤ) r

private def cosetCandidate (l : ℕ) (r : ℤ × ℤ × ℤ × ℤ) (c : Option (Fin l)) :
    ℤ × ℤ × ℤ × ℤ :=
  divCubicTuple (l : ℤ) (cosetRawTuple l r c)

/-- The subset of `Option (Fin l)` (`{none} ∪ {some j | j < l}`) for which the fourth entry of
`cosetRawTuple l r c` is divisible by `l`. -/
private def validCosets (l : ℕ) (r : ℤ × ℤ × ℤ × ℤ) : Finset (Option (Fin l)) :=
  (insert none ((Finset.univ : Finset (Fin l)).image some)).filter fun c =>
    (l : ℤ) ∣ (cosetRawTuple l r c).2.2.2

/-- Every prime `l ≥ 5` and tuple `r` with `hessianForm r ≢ (0, 0, 0) (mod l)` admits at most `3`
valid projective cosets in `validCosets l r`. -/
private theorem card_validCosets_le_three {l : ℕ} (hl : l.Prime) (hl5 : 5 ≤ l)
    (r : ℤ × ℤ × ℤ × ℤ)
    (hndvd : ¬ ((l : ℤ) ∣ (hessianForm r).1 ∧ (l : ℤ) ∣ (hessianForm r).2.1 ∧
                (l : ℤ) ∣ (hessianForm r).2.2)) :
    (validCosets l r).card ≤ 3 := by
  classical
  have : Fact l.Prime := ⟨hl⟩
  rcases r with ⟨p_r, q_r, r_r, s_r⟩
  -- Not all 4 coordinates `(p_r, q_r, r_r, s_r)` can vanish modulo `l`
  have hnot_all4 : ¬ ((l : ℤ) ∣ p_r ∧ (l : ℤ) ∣ q_r ∧ (l : ℤ) ∣ r_r ∧ (l : ℤ) ∣ s_r) := by
    rintro ⟨hp, hq, hr, hs⟩
    apply hndvd
    unfold hessianForm
    dsimp only
    refine ⟨dvd_sub (dvd_pow hq (by norm_num)) (dvd_mul_of_dvd_left hp r_r),
      dvd_sub (dvd_mul_of_dvd_left hq r_r) (dvd_mul_of_dvd_left hp s_r),
      dvd_sub (dvd_pow hr (by norm_num)) (dvd_mul_of_dvd_left hq s_r)⟩
  have h3_ne : (3 : ZMod l) ≠ 0 := by
    intro h3
    have hdvd3 : l ∣ 3 := (ZMod.natCast_eq_zero_iff 3 l).mp h3
    have hle3 : l ≤ 3 := Nat.le_of_dvd (by norm_num) hdvd3
    omega
  -- Define `P(X) = s_r X^3 - 3 r_r X^2 + 3 q_r X - p_r` over the field `ZMod l`
  let P : Polynomial (ZMod l) :=
    C (s_r : ZMod l) * X ^ 3 + C (-(3 * (r_r : ZMod l))) * X ^ 2 +
      C (3 * (q_r : ZMod l)) * X + C (-(p_r : ZMod l))
  have heval_P : ∀ j : Fin l,
      (l : ℤ) ∣ (cosetRawTuple l (p_r, q_r, r_r, s_r) (some j)).2.2.2 ↔
        P.eval (j.val : ZMod l) = 0 := by
    intro j
    have hraw : (cosetRawTuple l (p_r, q_r, r_r, s_r) (some j)).2.2.2 =
        s_r * (j.val : ℤ) ^ 3 - 3 * r_r * (j.val : ℤ) ^ 2 + 3 * q_r * (j.val : ℤ) - p_r := by
      dsimp [cosetRawTuple, actCubicMat]; ring
    rw [hraw, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hpe : P.eval (j.val : ZMod l) =
        ((s_r * (j.val : ℤ) ^ 3 - 3 * r_r * (j.val : ℤ) ^ 2 +
          3 * q_r * (j.val : ℤ) - p_r : ℤ) : ZMod l) := by
      dsimp [P]
      simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]
      push_cast
      ring
    rw [hpe]
  -- Count `some j ∈ validCosets l r` by mapping `j ↦ (j.val : ZMod l) ∈ P.roots.toFinset`
  let finRoots : Finset (Fin l) :=
    (Finset.univ : Finset (Fin l)).filter fun j =>
      (l : ℤ) ∣ (cosetRawTuple l (p_r, q_r, r_r, s_r) (some j)).2.2.2
  have hfinRoots_le : P ≠ 0 → finRoots.card ≤ P.natDegree := by
    intro hP_ne
    let toZ : Fin l → ZMod l := fun j => (j.val : ZMod l)
    have hinj : Set.InjOn toZ (finRoots : Set (Fin l)) := by
      intro j₁ _ j₂ _ heq
      dsimp [toZ] at heq
      have hv1 : (j₁.val : ZMod l).val = j₁.val := ZMod.val_natCast_of_lt j₁.isLt
      have hv2 : (j₂.val : ZMod l).val = j₂.val := ZMod.val_natCast_of_lt j₂.isLt
      apply Fin.ext
      rw [← hv1, ← hv2, heq]
    have himg : finRoots.image toZ ⊆ P.roots.toFinset := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      have hdvd := (Finset.mem_filter.mp hj).2
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
      exact (heval_P j).mp hdvd
    calc finRoots.card = (finRoots.image toZ).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ P.roots.toFinset.card := Finset.card_le_card himg
      _ ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
  -- Split `validCosets` into `{none}` (at most 1, or 0 if `¬ l ∣ s_r`) and `finRoots.image some`
  have hvc_sub : validCosets l (p_r, q_r, r_r, s_r) ⊆
      (if (l : ℤ) ∣ s_r then {none} else ∅) ∪ finRoots.image some := by
    intro c hc
    obtain ⟨hc_mem, hdvd⟩ := Finset.mem_filter.mp hc
    rw [Finset.mem_union]
    rcases Finset.mem_insert.mp hc_mem with rfl | hsome
    · left
      have hs : (cosetRawTuple l (p_r, q_r, r_r, s_r) none).2.2.2 = s_r := by
        dsimp [cosetRawTuple, actCubicMat]; ring
      rw [hs] at hdvd
      simp [hdvd]
    · right
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hsome
      exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hdvd⟩, rfl⟩
  by_cases hsr : (l : ℤ) ∣ s_r
  · -- `s_r ≡ 0 (mod l)`: `P` has degree `≤ 2` and `P ≠ 0`
    have hsr0 : (s_r : ZMod l) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd s_r l).mpr hsr
    have hP_quad : P = C (-(3 * (r_r : ZMod l))) * X ^ 2 +
        C (3 * (q_r : ZMod l)) * X + C (-(p_r : ZMod l)) := by
      dsimp [P]; rw [hsr0, map_zero, zero_mul, zero_add]
    have hdeg_le2 : P.natDegree ≤ 2 := by
      rw [hP_quad]
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
        · exact Polynomial.natDegree_C_mul_X_pow_le _ 2
        · exact le_trans
            (by simpa using Polynomial.natDegree_C_mul_X_pow_le (3 * (q_r : ZMod l)) 1)
            (by omega)
      · simp
    have hP_ne : P ≠ 0 := by
      intro h0
      have hc0_eq : P.coeff 0 = -(p_r : ZMod l) := by
        rw [hP_quad]; simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
      have hc1_eq : P.coeff 1 = 3 * (q_r : ZMod l) := by
        rw [hP_quad]; simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
      have hc2_eq : P.coeff 2 = -(3 * (r_r : ZMod l)) := by
        rw [hP_quad]; simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
      have hc0 : -(p_r : ZMod l) = 0 := by rw [← hc0_eq, h0, coeff_zero]
      have hc1 : 3 * (q_r : ZMod l) = 0 := by rw [← hc1_eq, h0, coeff_zero]
      have hc2 : -(3 * (r_r : ZMod l)) = 0 := by rw [← hc2_eq, h0, coeff_zero]
      have hp0 : (p_r : ZMod l) = 0 := neg_eq_zero.mp hc0
      have hq0 : (q_r : ZMod l) = 0 := (mul_eq_zero.mp hc1).resolve_left h3_ne
      have hr0 : (r_r : ZMod l) = 0 :=
        (mul_eq_zero.mp (neg_eq_zero.mp hc2)).resolve_left h3_ne
      exact hnot_all4 ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd p_r l).mp hp0,
        (ZMod.intCast_zmod_eq_zero_iff_dvd q_r l).mp hq0,
        (ZMod.intCast_zmod_eq_zero_iff_dvd r_r l).mp hr0, hsr⟩
    have hfr := le_trans (hfinRoots_le hP_ne) hdeg_le2
    calc (validCosets l (p_r, q_r, r_r, s_r)).card
        ≤ ((if (l : ℤ) ∣ s_r then ({none} : Finset (Option (Fin l))) else ∅) ∪
            finRoots.image some).card := Finset.card_le_card hvc_sub
      _ ≤ (if (l : ℤ) ∣ s_r then ({none} : Finset (Option (Fin l))) else ∅).card +
            (finRoots.image some).card := Finset.card_union_le _ _
      _ ≤ 1 + finRoots.card := by simp [hsr, Finset.card_image_le]
      _ ≤ 3 := by omega
  · -- `¬ (l ∣ s_r)`: `none` is excluded, `P` has `coeff 3 = s_r ≠ 0` and degree `≤ 3`
    have hsr_ne : (s_r : ZMod l) ≠ 0 :=
      fun h0 => hsr ((ZMod.intCast_zmod_eq_zero_iff_dvd s_r l).mp h0)
    have hdeg_le3 : P.natDegree ≤ 3 := by
      dsimp [P]
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
        · exact Polynomial.natDegree_C_mul_X_pow_le _ 3
        · exact le_trans (Polynomial.natDegree_C_mul_X_pow_le _ 2) (by omega)
      · exact le_trans (by simpa using Polynomial.natDegree_C_mul_X_pow_le (3 * (q_r : ZMod l)) 1)
          (by omega)
    have hP_ne : P ≠ 0 := by
      intro h0
      have hc3 : P.coeff 3 = 0 := by rw [h0, coeff_zero]
      dsimp [P] at hc3
      simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at hc3
      norm_num at hc3
      exact hsr_ne hc3
    have hfr := le_trans (hfinRoots_le hP_ne) hdeg_le3
    calc (validCosets l (p_r, q_r, r_r, s_r)).card
        ≤ ((if (l : ℤ) ∣ s_r then ({none} : Finset (Option (Fin l))) else ∅) ∪
            finRoots.image some).card := Finset.card_le_card hvc_sub
      _ ≤ (if (l : ℤ) ∣ s_r then ({none} : Finset (Option (Fin l))) else ∅).card +
            (finRoots.image some).card := Finset.card_union_le _ _
      _ ≤ 0 + finRoots.card := by simp [hsr, Finset.card_image_le]
      _ ≤ 3 := by omega

/-- **8-line Davenport Type-II reduction lemma**: every `t ∈ typeIIFinset l X` (`l` odd prime) lies
in the `SL₂(ℤ)`-orbit of `cosetCandidate l r c` for some non-Type-I
`r ∈ genReducedCubicFinset (X / l ^ 2)` and some `c ∈ validCosets l r`. -/
private theorem exists_typeII_reduced_rep {l X : ℕ} (hl : l.Prime) (hl2 : l ≠ 2)
    {t : ℤ × ℤ × ℤ × ℤ} (ht : t ∈ typeIIFinset l X) :
    ∃ r ∈ (genReducedCubicFinset (X / l ^ 2)).filter (fun r =>
        ¬ ((l : ℤ) ∣ (hessianForm r).1 ∧ (l : ℤ) ∣ (hessianForm r).2.1 ∧
           (l : ℤ) ∣ (hessianForm r).2.2)),
      ∃ c ∈ validCosets l r,
        ∃ g : SL(2, ℤ), actCubic g (cosetCandidate l r c) = t := by
  obtain ⟨htB, hl2_D, hnot_typeI⟩ := Finset.mem_filter.mp ht
  obtain ⟨hred, hD_le⟩ := (mem_posHessianBoxFinset_iff X t).mp htB
  have hlZ_prime : Prime (l : ℤ) := Nat.prime_iff_prime_int.mp hl
  have hlZ_pos : (0 : ℤ) < (l : ℤ) := by have := hl.pos; omega
  have hlZ_ne : (l : ℤ) ≠ 0 := hlZ_pos.ne'
  -- Step 1: pick `g₀ ∈ {1, S}` so `C₀ = (hessianForm (actCubic g₀ t)).2.2 > 0` and `¬ (l ∣ C₀)`
  have hg₀_exists : ∃ g₀ : SL(2, ℤ),
      0 < (hessianForm (actCubic g₀ t)).2.2 ∧
      ¬ ((l : ℤ) ∣ (hessianForm (actCubic g₀ t)).2.2) := by
    by_cases hlc : (l : ℤ) ∣ (hessianForm t).2.2
    · have hnla : ¬ ((l : ℤ) ∣ (hessianForm t).1) := by
        intro hla
        apply hnot_typeI
        refine ⟨hla, ?_, hlc⟩
        obtain ⟨ka, hka⟩ := hla
        obtain ⟨kc, hkc⟩ := hlc
        have h4ac : (l : ℤ) ^ 2 ∣ 4 * (hessianForm t).1 * (hessianForm t).2.2 :=
          ⟨4 * ka * kc, by rw [hka, hkc]; ring⟩
        have hb2 : (l : ℤ) ^ 2 ∣ (hessianForm t).2.1 ^ 2 := by
          have : (hessianForm t).2.1 ^ 2 =
              4 * (hessianForm t).1 * (hessianForm t).2.2 - hessianAbsDiscr t := by
            unfold hessianAbsDiscr; ring
          rw [this]; exact dvd_sub h4ac hl2_D
        exact hlZ_prime.dvd_of_dvd_pow (dvd_trans (dvd_pow_self _ (by norm_num)) hb2)
      refine ⟨ModularGroup.S, ?_⟩
      have hc_eq : (hessianForm (actCubic ModularGroup.S t)).2.2 = (hessianForm t).1 := by
        rw [hessianForm_actCubic]; simp [actQuad, actQuadMat, ModularGroup.S]
      rw [hc_eq]
      exact ⟨hred.2.1, hnla⟩
    · refine ⟨1, ?_⟩
      rw [actCubic_one]
      exact ⟨lt_of_lt_of_le hred.2.1 hred.2.2.1, hlc⟩
  obtain ⟨g₀, hC₀_pos, hC₀_ndvd⟩ := hg₀_exists
  set t₀ := actCubic g₀ t
  set A₀ := (hessianForm t₀).1
  set B₀ := (hessianForm t₀).2.1
  set C₀ := (hessianForm t₀).2.2
  -- Step 2: coprimality `IsCoprime (2 * C₀) (l^2)` and shift `T_lower k` so `l^2 ∣ B, A, P` and `l ∣ Q₁`
  have hcop_l_2 : IsCoprime (2 : ℤ) (l : ℤ) := by
    refine (Prime.coprime_iff_not_dvd (Int.prime_two)).mpr ?_
    intro h2
    have h2n : 2 ∣ l := Int.ofNat_dvd.mp h2
    exact hl2 ((Nat.dvd_prime hl).mp h2n |>.resolve_left (by norm_num)).symm
  have hcop_C₀_l : IsCoprime C₀ (l : ℤ) :=
    ((hlZ_prime.coprime_iff_not_dvd).mpr hC₀_ndvd).symm
  have hcop_2C₀_l2 : IsCoprime (2 * C₀) ((l : ℤ) ^ 2) :=
    (hcop_l_2.mul_left hcop_C₀_l).pow_right
  have hcop_4C₀_l2 : IsCoprime (4 * C₀) ((l : ℤ) ^ 2) := by
    have h4 : (4 : ℤ) = 2 * 2 := by ring
    rw [h4, mul_assoc]
    exact (hcop_l_2.mul_left (hcop_l_2.mul_left hcop_C₀_l)).pow_right
  have hcop_C₀_l2 : IsCoprime C₀ ((l : ℤ) ^ 2) := hcop_C₀_l.pow_right
  obtain ⟨u₀, v₀, huv₀⟩ := hcop_2C₀_l2
  let k : ℤ := -B₀ * u₀
  let g₁ : SL(2, ℤ) := g₀ * sl2zLower k
  let t₁ := actCubic g₁ t
  have ht₁_eq : t₁ = actCubic (sl2zLower k) t₀ := actCubic_mul g₀ (sl2zLower k) t
  have hC₁_eq : (hessianForm t₁).2.2 = C₀ := by
    rw [ht₁_eq, hessianForm_actCubic]; simp [actQuad, actQuadMat, sl2zLower, C₀]
  have hB₁_dvd : (l : ℤ) ^ 2 ∣ (hessianForm t₁).2.1 := by
    have hBeq : (hessianForm t₁).2.1 = B₀ + 2 * C₀ * k := by
      rw [ht₁_eq, hessianForm_actCubic]; simp [actQuad, actQuadMat, sl2zLower, B₀, C₀]
    rw [hBeq]
    refine ⟨B₀ * v₀, ?_⟩
    dsimp [k]
    calc B₀ + 2 * C₀ * (-B₀ * u₀) = B₀ * (1 - u₀ * (2 * C₀)) := by ring
      _ = B₀ * (v₀ * (l : ℤ) ^ 2) := by congr 1; linarith
      _ = (l : ℤ) ^ 2 * (B₀ * v₀) := by ring
  have hD₁_eq : hessianAbsDiscr t₁ = hessianAbsDiscr t := hessianAbsDiscr_actCubic g₁ t
  have hA₁_dvd : (l : ℤ) ^ 2 ∣ (hessianForm t₁).1 := by
    have h4AC : (l : ℤ) ^ 2 ∣ (4 * C₀) * (hessianForm t₁).1 := by
      have hid : (4 * C₀) * (hessianForm t₁).1 =
          hessianAbsDiscr t₁ + (hessianForm t₁).2.1 ^ 2 := by
        unfold hessianAbsDiscr; dsimp only; rw [hC₁_eq]; ring
      rw [hid, hD₁_eq]
      obtain ⟨kb, hkb⟩ := hB₁_dvd
      exact dvd_add hl2_D ⟨(l : ℤ) ^ 2 * kb ^ 2, by rw [hkb]; ring⟩
    exact hcop_4C₀_l2.symm.dvd_of_dvd_mul_left h4AC
  have hP_dvd : (l : ℤ) ^ 2 ∣ t₁.1 := by
    have hsyzP : C₀ * t₁.1 = t₁.2.1 * (hessianForm t₁).2.1 - t₁.2.2.1 * (hessianForm t₁).1 := by
      rw [← hC₁_eq]; unfold hessianForm; dsimp only; ring
    have hdvd_CP : (l : ℤ) ^ 2 ∣ C₀ * t₁.1 := by
      rw [hsyzP]
      exact dvd_sub (dvd_mul_of_dvd_right hB₁_dvd _) (dvd_mul_of_dvd_right hA₁_dvd _)
    exact hcop_C₀_l2.symm.dvd_of_dvd_mul_left hdvd_CP
  have hQ₁_dvd : (l : ℤ) ∣ t₁.2.1 := by
    have hQ2 : (l : ℤ) ^ 2 ∣ t₁.2.1 ^ 2 := by
      have : t₁.2.1 ^ 2 = (hessianForm t₁).1 + t₁.1 * t₁.2.2.1 := by
        unfold hessianForm; dsimp only; ring
      rw [this]
      exact dvd_add hA₁_dvd (dvd_mul_of_dvd_left hP_dvd _)
    exact hlZ_prime.dvd_of_dvd_pow (dvd_trans (dvd_pow_self _ (by norm_num)) hQ2)
  -- Step 3: rescale `t' = (P / l^2, Q₁ / l, R₁, l * S')` and Gauss-reduce `t'` to `r = actCubic h t'`
  obtain ⟨P', hP'⟩ := hP_dvd
  obtain ⟨Q₁', hQ₁'⟩ := hQ₁_dvd
  let t' : ℤ × ℤ × ℤ × ℤ := (P', Q₁', t₁.2.2.1, (l : ℤ) * t₁.2.2.2)
  have hlt₁_eq : scaleCubicTuple (l : ℤ) t₁ = actCubicMat (l : ℤ) 0 0 1 t' := by
    rcases t₁ with ⟨P, Q₁, R₁, S'⟩
    dsimp only at hP' hQ₁'
    unfold scaleCubicTuple actCubicMat
    dsimp only [t']
    rw [hP', hQ₁']
    refine Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))
  have hD'_mul : (l : ℤ) ^ 2 * hessianAbsDiscr t' = hessianAbsDiscr t := by
    have h1 := hessianAbsDiscr_actCubicMat (l : ℤ) 0 0 1 t'
    have h2 : hessianAbsDiscr (scaleCubicTuple (l : ℤ) t₁) = (l : ℤ) ^ 4 * hessianAbsDiscr t₁ := by
      rcases t₁ with ⟨P, Q₁, R₁, S'⟩
      unfold hessianAbsDiscr hessianForm scaleCubicTuple; dsimp only; ring
    rw [← hlt₁_eq, h2, hD₁_eq] at h1
    have hl4_pos : (0 : ℤ) < (l : ℤ) ^ 4 := pow_pos hlZ_pos 4
    have hmul4 : (l : ℤ) ^ 4 * ((l : ℤ) ^ 2 * hessianAbsDiscr t') =
        (l : ℤ) ^ 4 * hessianAbsDiscr t := by linarith [show ((l : ℤ) * 1 - 0 * 0) ^ 6 = (l : ℤ) ^ 4 * (l : ℤ) ^ 2 by ring]
    exact mul_left_cancel₀ hl4_pos.ne' hmul4
  have hC'_eq : (hessianForm t').2.2 = C₀ := by
    rcases t₁ with ⟨P, Q₁, R₁, S'⟩
    dsimp only at hP' hQ₁' hC₁_eq
    rw [← hC₁_eq]
    unfold hessianForm; dsimp only [t']; rw [hQ₁']; ring
  have hD'_pos : 0 < hessianAbsDiscr t' := by
    have hD_pos : 0 < hessianAbsDiscr t := hred.2.2.2.2.2.2
    rw [← hD'_mul] at hD_pos; nlinarith
  have hD'_le : hessianAbsDiscr t' ≤ ((X / l ^ 2 : ℕ) : ℤ) := by
    have hnn : 0 ≤ hessianAbsDiscr t' := hD'_pos.le
    have hnat : (hessianAbsDiscr t').toNat * l ^ 2 ≤ X := by
      have hZ : ((hessianAbsDiscr t').toNat : ℤ) * ((l ^ 2 : ℕ) : ℤ) ≤ (X : ℤ) := by
        rw [Int.toNat_of_nonneg hnn]
        push_cast
        linarith
      exact_mod_cast hZ
    have hle_div : (hessianAbsDiscr t').toNat ≤ X / l ^ 2 :=
      (Nat.le_div_iff_mul_le (pow_pos hl.pos 2)).mpr hnat
    have hZ2 : ((hessianAbsDiscr t').toNat : ℤ) ≤ ((X / l ^ 2 : ℕ) : ℤ) := by
      exact_mod_cast hle_div
    rwa [Int.toNat_of_nonneg hnn] at hZ2
  have hA'_pos : 0 < (hessianForm t').1 := by
    have hD'_def : 4 * (hessianForm t').1 * C₀ - (hessianForm t').2.1 ^ 2 = hessianAbsDiscr t' := by
      unfold hessianAbsDiscr; dsimp only; rw [hC'_eq]
    nlinarith [sq_nonneg (hessianForm t').2.1]
  obtain ⟨h, hh_red⟩ := exists_sl2z_gauss_reduced (hessianForm t') hA'_pos (by
    unfold hessianAbsDiscr at hD'_pos; exact hD'_pos)
  let r := actCubic h t'
  have hr_mem : r ∈ genReducedCubicFinset (X / l ^ 2) := by
    rw [mem_genReducedCubicFinset_iff]
    have hh_eq : hessianForm r = actQuad h (hessianForm t') := hessianForm_actCubic h t'
    have hd_eq : hessianAbsDiscr r = hessianAbsDiscr t' := hessianAbsDiscr_actCubic h t'
    refine ⟨?_, by rw [hd_eq]; exact hD'_le⟩
    unfold IsGenHessianReduced
    rw [hh_eq, hd_eq]
    dsimp only at hh_red ⊢
    exact ⟨hh_red.1, hh_red.2.1, hh_red.2.2.1, hh_red.2.2.2.1, hh_red.2.2.2.2, hD'_pos⟩
  have hr_ndvd : ¬ ((l : ℤ) ∣ (hessianForm r).1 ∧ (l : ℤ) ∣ (hessianForm r).2.1 ∧
                    (l : ℤ) ∣ (hessianForm r).2.2) := by
    rintro ⟨ha_r, hb_r, hc_r⟩
    apply hC₀_ndvd
    have ht'_hess : hessianForm t' = actQuad h⁻¹ (hessianForm r) := by
      rw [hessianForm_actCubic, actQuad_inv_cancel]
    rw [← hC'_eq, ht'_hess]
    unfold actQuad actQuadMat; dsimp only
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left ha_r _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hb_r _) _))
      (dvd_mul_of_dvd_left hc_r _)
  -- Step 4: factor `((α * l, β), (γ * l, δ))` with `h⁻¹ = ((α, β), (γ, δ))` into `δ_c * diag(l, 1) * γ₀`
  let α := h⁻¹.1 0 0
  let β := h⁻¹.1 0 1
  let γ := h⁻¹.1 1 0
  let δ := h⁻¹.1 1 1
  have hdet_inv : α * δ - β * γ = 1 := sl2z_det_eq h⁻¹
  have hM_eq : scaleCubicTuple (l : ℤ) t₁ =
      actCubicMat (α * (l : ℤ)) β (γ * (l : ℤ)) δ r := by
    have ht'_r : t' = actCubic h⁻¹ r := (actCubic_inv_cancel h t').symm
    rw [hlt₁_eq, ht'_r]
    unfold actCubic
    rw [actCubicMat_comp]
    congr 1 <;> ring
  by_cases hlβ : (l : ℤ) ∣ β
  · -- Case A (`c = none`): `β = l * β₀`
    obtain ⟨β₀, hβ₀⟩ := hlβ
    let γ₀ : SL(2, ℤ) := ⟨!![α, β₀; γ * (l : ℤ), δ], by
      simp only [Matrix.det_fin_two_of]
      rw [hβ₀] at hdet_inv; linarith⟩
    have hcompA : actCubicMat (α * (l : ℤ)) β (γ * (l : ℤ)) δ r =
        actCubic γ₀ (cosetRawTuple l r none) := by
      unfold actCubic cosetRawTuple
      rw [actCubicMat_comp]
      dsimp only [γ₀]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      rw [hβ₀]
      congr 1 <;> ring
    have hraw_eq : cosetRawTuple l r none = scaleCubicTuple (l : ℤ) (actCubic γ₀⁻¹ t₁) := by
      have h1 : actCubic γ₀⁻¹ (scaleCubicTuple (l : ℤ) t₁) = cosetRawTuple l r none := by
        rw [hM_eq, hcompA, actCubic_inv_cancel]
      rw [← h1]
      unfold actCubic
      exact actCubicMat_scale _ _ _ _ (l : ℤ) t₁
    have hc_valid : none ∈ validCosets l r := by
      unfold validCosets
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_insert_self _ _, ?_⟩
      rw [hraw_eq]
      exact ⟨(actCubic γ₀⁻¹ t₁).2.2.2, rfl⟩
    have hcand_eq : cosetCandidate l r none = actCubic γ₀⁻¹ t₁ := by
      unfold cosetCandidate
      rw [hraw_eq, divCubicTuple_scaleCubicTuple hlZ_ne]
    refine ⟨r, Finset.mem_filter.mpr ⟨hr_mem, hr_ndvd⟩, none, hc_valid, γ₀ * g₁⁻¹, ?_⟩
    rw [actCubic_mul, hcand_eq, actCubic_inv_left, actCubic_inv_cancel]
  · -- Case B (`c = some j`): `¬ (l ∣ β)`, choose `j < l` with `l ∣ (j * β + δ)`
    have hcop_β : IsCoprime β (l : ℤ) := ((hlZ_prime.coprime_iff_not_dvd).mpr hlβ).symm
    obtain ⟨u_b, v_b, huv_b⟩ := hcop_β
    let j_Z : ℤ := (-δ * u_b) % (l : ℤ)
    have hj_nn : 0 ≤ j_Z := Int.emod_nonneg _ hlZ_ne
    have hj_lt : j_Z < (l : ℤ) := Int.emod_lt_of_pos _ hlZ_pos
    let j : Fin l := ⟨j_Z.toNat, by
      have : (j_Z.toNat : ℤ) < (l : ℤ) := by rwa [Int.toNat_of_nonneg hj_nn]
      exact_mod_cast this⟩
    have hj_cast : (j.val : ℤ) = j_Z := Int.toNat_of_nonneg hj_nn
    have hdvd_jβδ : (l : ℤ) ∣ ((j.val : ℤ) * β + δ) := by
      rw [hj_cast]
      let q_div : ℤ := (-δ * u_b) / (l : ℤ)
      have hmod_eq : (l : ℤ) * q_div + j_Z = -δ * u_b := Int.mul_ediv_add_emod (-δ * u_b) (l : ℤ)
      refine ⟨δ * v_b - q_div * β, ?_⟩
      have h1 : j_Z * β + δ = (-δ * u_b - (l : ℤ) * q_div) * β + δ * (u_b * β + v_b * (l : ℤ)) := by
        have h1_u : u_b * β + v_b * (l : ℤ) = 1 := huv_b
        have hj_sub : j_Z = -δ * u_b - (l : ℤ) * q_div := by linarith
        rw [h1_u, hj_sub]; ring
      rw [h1]; ring
    obtain ⟨m₀, hm₀⟩ := hdvd_jβδ
    let γ₀ : SL(2, ℤ) := ⟨!![(j.val : ℤ) * α + γ, m₀; -α * (l : ℤ), -β], by
      simp only [Matrix.det_fin_two_of]
      calc ((j.val : ℤ) * α + γ) * (-β) - m₀ * (-α * (l : ℤ))
          = -(j.val : ℤ) * α * β - β * γ + α * ((l : ℤ) * m₀) := by ring
        _ = -(j.val : ℤ) * α * β - β * γ + α * ((j.val : ℤ) * β + δ) := by rw [← hm₀]
        _ = α * δ - β * γ := by ring
        _ = 1 := hdet_inv⟩
    have hcompB : actCubicMat (α * (l : ℤ)) β (γ * (l : ℤ)) δ r =
        actCubic γ₀ (cosetRawTuple l r (some j)) := by
      unfold actCubic cosetRawTuple
      rw [actCubicMat_comp]
      dsimp only [γ₀]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      have h4 : (l : ℤ) * m₀ + (j.val : ℤ) * -β = δ := by linarith
      congr 1
      · ring
      · ring
      · ring
      · exact h4.symm
    have hraw_eq : cosetRawTuple l r (some j) = scaleCubicTuple (l : ℤ) (actCubic γ₀⁻¹ t₁) := by
      have h1 : actCubic γ₀⁻¹ (scaleCubicTuple (l : ℤ) t₁) = cosetRawTuple l r (some j) := by
        rw [hM_eq, hcompB, actCubic_inv_cancel]
      rw [← h1]
      unfold actCubic
      exact actCubicMat_scale _ _ _ _ (l : ℤ) t₁
    have hc_valid : some j ∈ validCosets l r := by
      unfold validCosets
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩), ?_⟩
      rw [hraw_eq]
      exact ⟨(actCubic γ₀⁻¹ t₁).2.2.2, rfl⟩
    have hcand_eq : cosetCandidate l r (some j) = actCubic γ₀⁻¹ t₁ := by
      unfold cosetCandidate
      rw [hraw_eq, divCubicTuple_scaleCubicTuple hlZ_ne]
    refine ⟨r, Finset.mem_filter.mpr ⟨hr_mem, hr_ndvd⟩, some j, hc_valid, γ₀ * g₁⁻¹, ?_⟩
    rw [actCubic_mul, hcand_eq, actCubic_inv_left, actCubic_inv_cancel]

/-- **Davenport Type-II uniform `O(X / l^2)` theorem**: for every prime `l ≥ 5` and `X : ℕ`,
`#(typeIIFinset l X) ≤ 142020 * X / l^2`. -/
theorem card_typeII_le {l : ℕ} (hl : l.Prime) (hl5 : 5 ≤ l) (X : ℕ) :
    ((typeIIFinset l X).card : ℝ) ≤ 142020 * (X : ℝ) / (l : ℝ) ^ 2 := by
  classical
  have hl2 : l ≠ 2 := by omega
  have hl_pos : (0 : ℝ) < (l : ℝ) := by positivity
  let R_set := (genReducedCubicFinset (X / l ^ 2)).filter fun r =>
    ¬ ((l : ℤ) ∣ (hessianForm r).1 ∧ (l : ℤ) ∣ (hessianForm r).2.1 ∧
       (l : ℤ) ∣ (hessianForm r).2.2)
  let Pairs := R_set.sigma fun r => validCosets l r
  let orbOf : (Σ _r : ℤ × ℤ × ℤ × ℤ, Option (Fin l)) → Finset (ℤ × ℤ × ℤ × ℤ) := fun rc =>
    (typeIIFinset l X).filter fun t => ∃ g : SL(2, ℤ), actCubic g (cosetCandidate l rc.1 rc.2) = t
  have hcover : typeIIFinset l X ⊆ Pairs.biUnion orbOf := by
    intro t ht
    obtain ⟨r, hr, c, hc, g, hg⟩ := exists_typeII_reduced_rep hl hl2 ht
    exact Finset.mem_biUnion.mpr ⟨⟨r, c⟩, Finset.mem_sigma.mpr ⟨hr, hc⟩,
      Finset.mem_filter.mpr ⟨ht, g, hg⟩⟩
  have horb_le : ∀ rc ∈ Pairs, (orbOf rc).card ≤ 9 := by
    intro rc _
    refine card_sl2z_orbit_posHessianBox_le X (cosetCandidate l rc.1 rc.2) (orbOf rc) ?_ ?_
    · exact Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    · intro t ht
      exact (Finset.mem_filter.mp ht).2
  have hPairs_card : Pairs.card ≤ 3 * (genReducedCubicFinset (X / l ^ 2)).card := by
    dsimp [Pairs]
    rw [Finset.card_sigma]
    calc (∑ r ∈ R_set, (validCosets l r).card)
        ≤ ∑ _r ∈ R_set, 3 := by
          refine Finset.sum_le_sum fun r hr => ?_
          exact card_validCosets_le_three hl hl5 r (Finset.mem_filter.mp hr).2
      _ = 3 * R_set.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ 3 * (genReducedCubicFinset (X / l ^ 2)).card :=
          Nat.mul_le_mul_left 3 (Finset.card_le_card (Finset.filter_subset _ _))
  have hcard_nat : (typeIIFinset l X).card ≤ 27 * (genReducedCubicFinset (X / l ^ 2)).card := by
    calc (typeIIFinset l X).card
        ≤ (Pairs.biUnion orbOf).card := Finset.card_le_card hcover
      _ ≤ ∑ rc ∈ Pairs, (orbOf rc).card := Finset.card_biUnion_le
      _ ≤ ∑ _rc ∈ Pairs, 9 := Finset.sum_le_sum horb_le
      _ = 9 * Pairs.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ 9 * (3 * (genReducedCubicFinset (X / l ^ 2)).card) :=
          Nat.mul_le_mul_left 9 hPairs_card
      _ = 27 * (genReducedCubicFinset (X / l ^ 2)).card := by ring
  have hcard_R : ((typeIIFinset l X).card : ℝ) ≤
      27 * ((genReducedCubicFinset (X / l ^ 2)).card : ℝ) := by exact_mod_cast hcard_nat
  have hgen := card_genReducedCubicFinset_le (X / l ^ 2)
  have hdiv_le : ((X / l ^ 2 : ℕ) : ℝ) ≤ (X : ℝ) / (l : ℝ) ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hl_pos)]
    have hN : (X / l ^ 2) * l ^ 2 ≤ X := Nat.div_mul_le_self X (l ^ 2)
    exact_mod_cast hN
  calc ((typeIIFinset l X).card : ℝ)
      ≤ 27 * (5260 * ((X / l ^ 2 : ℕ) : ℝ)) := by linarith
    _ ≤ 27 * (5260 * ((X : ℝ) / (l : ℝ) ^ 2)) := by linarith
    _ = 142020 * (X : ℝ) / (l : ℝ) ^ 2 := by ring

/-! ### Part 5: Sieve sandwich and uniform squareful-discriminant tail bound -/

/-- Positive-`p` Hessian-reduced tuples `t ∈ posHessianBoxFinset X` whose residue modulo
`cubicSieveModulus Z` passes the local admissibility conditions up to prime cutoff `Z`. -/
def sievedPosHessianFinset (Z X : ℕ) : Finset (ℤ × ℤ × ℤ × ℤ) :=
  (posHessianBoxFinset X).filter fun t =>
    toZModTuple (cubicSieveModulus Z) t ∈ admissibleSieveFinset Z

/-- Positive-`p` Hessian-reduced tuples `t ∈ posHessianBoxFinset X` whose discriminant is divisible
by `l^2` for some prime `l ∈ [Z + 1, X]`. -/
def squarefulTailFinset (Z X : ℕ) : Finset (ℤ × ℤ × ℤ × ℤ) :=
  (posHessianBoxFinset X).filter fun t =>
    ∃ l ∈ (Finset.Icc (Z + 1) X).filter Nat.Prime, (l : ℤ) ^ 2 ∣ hessianAbsDiscr t

/-- Lower sieve inclusion: every fundamental tuple `t ∈ posHessianFundFinset X` passes the finite
local sieve at every cutoff `Z`. -/
theorem posHessianFundFinset_subset_sieved (Z X : ℕ) :
    posHessianFundFinset X ⊆ sievedPosHessianFinset Z X := by
  intro t ht
  obtain ⟨hred, hDX, hfund⟩ := (mem_posHessianFundFinset_iff X t).mp ht
  rw [isFundHessianTuple_iff] at hfund
  refine Finset.mem_filter.mpr ⟨(mem_posHessianBoxFinset_iff X t).mpr ⟨hred, hDX⟩, ?_⟩
  rw [mem_admissibleSieveFinset_toZModTuple_iff]
  refine ⟨hfund.1, hfund.2.1, fun l hl => ?_⟩
  obtain ⟨hlp, hl2⟩ := oddPrimesUpTo_spec Z l hl
  exact hfund.2.2 l hlp hl2

/-- Upper sieve inclusion: every locally admissible tuple `t ∈ sievedPosHessianFinset Z X` is
either fundamental (`t ∈ posHessianFundFinset X`) or lies in `squarefulTailFinset Z X`. -/
theorem sievedPosHessianFinset_subset_fund_union_tail (Z X : ℕ) :
    sievedPosHessianFinset Z X ⊆ posHessianFundFinset X ∪ squarefulTailFinset Z X := by
  intro t ht
  obtain ⟨htB, hadm⟩ := Finset.mem_filter.mp ht
  obtain ⟨hred, hDX⟩ := (mem_posHessianBoxFinset_iff X t).mp htB
  obtain ⟨h16_0, h16_4, hnodvd⟩ := (mem_admissibleSieveFinset_toZModTuple_iff Z t).mp hadm
  rw [Finset.mem_union]
  by_cases hfund : IsFundHessianTuple t
  · left
    exact (mem_posHessianFundFinset_iff X t).mpr ⟨hred, hDX, hfund⟩
  · right
    have hex : ∃ l : ℕ, l.Prime ∧ l ≠ 2 ∧ (l : ℤ) ^ 2 ∣ hessianAbsDiscr t := by
      by_contra hno
      exact hfund (isFundHessianTuple_iff.mpr
        ⟨h16_0, h16_4, fun l hlp hl2 hdvd => hno ⟨l, hlp, hl2, hdvd⟩⟩)
    obtain ⟨l, hlp, hl2, hdvd⟩ := hex
    have hl3 : 3 ≤ l := by
      have := hlp.two_le
      omega
    have hl_gt_Z : Z + 1 ≤ l := by
      by_contra hle
      have hlZ : l ≤ Z := by omega
      have hmem : l ∈ oddPrimesUpTo Z :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl3, hlZ⟩, hlp⟩
      exact hnodvd l hmem hdvd
    have hl_le_X : l ≤ X := by
      have hD_pos : 0 < hessianAbsDiscr t := hred.2.2.2.2.2.2
      obtain ⟨k, hk⟩ := hdvd
      have hk_pos : 1 ≤ k := by
        have : 0 < (l : ℤ) ^ 2 := by positivity
        nlinarith
      have hlZ_le : (l : ℤ) ≤ (X : ℤ) := by
        have hl1 : (1 : ℤ) ≤ (l : ℤ) := by omega
        nlinarith
      exact_mod_cast hlZ_le
    refine Finset.mem_filter.mpr ⟨htB, l, ?_, hdvd⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl_gt_Z, hl_le_X⟩, hlp⟩

/-- Quantitative sieve sandwich: the difference between `#(posHessianFundFinset X)` and
`#(sievedPosHessianFinset Z X)` is bounded by `#(squarefulTailFinset Z X)`. -/
theorem abs_card_posHessianFundFinset_sub_sieved_le (Z X : ℕ) :
    |((posHessianFundFinset X).card : ℝ) - ((sievedPosHessianFinset Z X).card : ℝ)| ≤
      ((squarefulTailFinset Z X).card : ℝ) := by
  have h1 : (posHessianFundFinset X).card ≤ (sievedPosHessianFinset Z X).card :=
    Finset.card_le_card (posHessianFundFinset_subset_sieved Z X)
  have h2 : (sievedPosHessianFinset Z X).card ≤
      (posHessianFundFinset X).card + (squarefulTailFinset Z X).card :=
    le_trans (Finset.card_le_card (sievedPosHessianFinset_subset_fund_union_tail Z X))
      (Finset.card_union_le _ _)
  have h1R : ((posHessianFundFinset X).card : ℝ) ≤ ((sievedPosHessianFinset Z X).card : ℝ) := by
    exact_mod_cast h1
  have h2R : ((sievedPosHessianFinset Z X).card : ℝ) ≤
      ((posHessianFundFinset X).card : ℝ) + ((squarefulTailFinset Z X).card : ℝ) := by
    exact_mod_cast h2
  rw [abs_le]
  constructor <;> linarith

/-- Combined small-prime Type-I bound (`l ∣ p` plus `¬ (l ∣ p)` from `CubicSquarefulTail`). -/
private theorem card_typeIFinset_small_le {X l : ℕ} (hX : 1 ≤ X) (hl : l.Prime) :
    ((typeIFinset l X).card : ℝ) ≤
      4000 * (X : ℝ) / (l : ℝ) ^ 2 +
      1220 * (X : ℝ) ^ ((3 : ℝ) / 4) / (l : ℝ) +
      20 * (X : ℝ) ^ ((1 : ℝ) / 2) := by
  let S₁ := (posHessianBoxFinset X).filter fun t =>
    (l : ℤ) ∣ t.1 ∧ (l : ℤ) ∣ (hessianForm t).1 ∧
      (l : ℤ) ∣ (hessianForm t).2.1 ∧ (l : ℤ) ∣ (hessianForm t).2.2
  let S₂ := (posHessianBoxFinset X).filter fun t =>
    ¬ ((l : ℤ) ∣ t.1) ∧ (l : ℤ) ∣ (hessianForm t).1 ∧ (l : ℤ) ∣ (hessianForm t).2.1
  have hsub : typeIFinset l X ⊆ S₁ ∪ S₂ := by
    intro t ht
    obtain ⟨htB, ha, hb, hc⟩ := Finset.mem_filter.mp ht
    rw [Finset.mem_union]
    by_cases hp : (l : ℤ) ∣ t.1
    · left; exact Finset.mem_filter.mpr ⟨htB, hp, ha, hb, hc⟩
    · right; exact Finset.mem_filter.mpr ⟨htB, hp, ha, hb⟩
  have hcard_nat : (typeIFinset l X).card ≤ S₁.card + S₂.card :=
    le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hcard_R : ((typeIFinset l X).card : ℝ) ≤ (S₁.card : ℝ) + (S₂.card : ℝ) := by
    exact_mod_cast hcard_nat
  have h1 := card_typeI_dvd_p_le hX hl
  have h2 := card_typeI_coprime_le hX hl
  change (S₁.card : ℝ) ≤ _ at h1
  change (S₂.card : ℝ) ≤ _ at h2
  have hadd :
      (2000 * (X : ℝ) / (l : ℝ) ^ 2 + 620 * (X : ℝ) ^ ((3 : ℝ) / 4) / (l : ℝ)) +
      (2000 * (X : ℝ) / (l : ℝ) ^ 2 + 600 * (X : ℝ) ^ ((3 : ℝ) / 4) / (l : ℝ) +
        20 * (X : ℝ) ^ ((1 : ℝ) / 2)) =
      4000 * (X : ℝ) / (l : ℝ) ^ 2 +
      1220 * (X : ℝ) ^ ((3 : ℝ) / 4) / (l : ℝ) +
      20 * (X : ℝ) ^ ((1 : ℝ) / 2) := by ring
  linarith

/-- **Explicit uniform squareful-discriminant tail bound**: for every prime cutoff `Z ≥ 4` and
every `X ≥ 1`,
`#(squarefulTailFinset Z X) ≤ 150000 * X / Z + 2500 * X^{19/20}`. -/
theorem card_squarefulTailFinset_le {Z X : ℕ} (hZ : 4 ≤ Z) (hX : 1 ≤ X) :
    ((squarefulTailFinset Z X).card : ℝ) ≤
      150000 * (X : ℝ) / (Z : ℝ) + 2500 * (X : ℝ) ^ ((19 : ℝ) / 20) := by
  classical
  have hZ1 : 1 ≤ Z := by omega
  have hZ_pos : (0 : ℝ) < (Z : ℝ) := by positivity
  have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  let L₀ : ℕ := Nat.floor ((X : ℝ) ^ ((2 : ℝ) / 5))
  have hX25_ge1 : (1 : ℝ) ≤ (X : ℝ) ^ ((2 : ℝ) / 5) :=
    Real.one_le_rpow hX_ge1 (by norm_num)
  have hL₀_ge1 : 1 ≤ L₀ := Nat.le_floor (by simpa using hX25_ge1)
  have hL₀_pos : (0 : ℝ) < (L₀ : ℝ) := by positivity
  have hL₀_le : (L₀ : ℝ) ≤ (X : ℝ) ^ ((2 : ℝ) / 5) := Nat.floor_le (by positivity)
  have hL₀_lo : (1 / 2 : ℝ) * (X : ℝ) ^ ((2 : ℝ) / 5) ≤ (L₀ : ℝ) := by
    have hlt : (X : ℝ) ^ ((2 : ℝ) / 5) < (L₀ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hge1 : (1 : ℝ) ≤ (L₀ : ℝ) := by exact_mod_cast hL₀_ge1
    linarith
  let P_all := (Finset.Icc (Z + 1) X).filter Nat.Prime
  let P_small := P_all.filter (· ≤ L₀)
  let P_large := P_all.filter (fun l => ¬ (l ≤ L₀))
  -- Cover `squarefulTailFinset Z X` by Type II + small-prime Type I + large-prime Type I
  have hcover : squarefulTailFinset Z X ⊆
      P_all.biUnion (fun l => typeIFinset l X ∪ typeIIFinset l X) := by
    intro t ht
    obtain ⟨htB, l, hl_mem, hdvd⟩ := Finset.mem_filter.mp ht
    refine Finset.mem_biUnion.mpr ⟨l, hl_mem, ?_⟩
    rw [Finset.mem_union]
    by_cases hI : (l : ℤ) ∣ (hessianForm t).1 ∧ (l : ℤ) ∣ (hessianForm t).2.1 ∧
                  (l : ℤ) ∣ (hessianForm t).2.2
    · left; exact Finset.mem_filter.mpr ⟨htB, hI⟩
    · right; exact Finset.mem_filter.mpr ⟨htB, hdvd, hI⟩
  have hcard_split : ((squarefulTailFinset Z X).card : ℝ) ≤
      (∑ l ∈ P_all, ((typeIIFinset l X).card : ℝ)) +
      (∑ l ∈ P_small, ((typeIFinset l X).card : ℝ)) +
      (∑ l ∈ P_large, ((typeIFinset l X).card : ℝ)) := by
    have hnat : (squarefulTailFinset Z X).card ≤
        ∑ l ∈ P_all, ((typeIFinset l X).card + (typeIIFinset l X).card) := by
      calc (squarefulTailFinset Z X).card
          ≤ (P_all.biUnion (fun l => typeIFinset l X ∪ typeIIFinset l X)).card :=
            Finset.card_le_card hcover
        _ ≤ ∑ l ∈ P_all, (typeIFinset l X ∪ typeIIFinset l X).card := Finset.card_biUnion_le
        _ ≤ ∑ l ∈ P_all, ((typeIFinset l X).card + (typeIIFinset l X).card) :=
            Finset.sum_le_sum fun l _ => Finset.card_union_le _ _
    have hR : ((squarefulTailFinset Z X).card : ℝ) ≤
        (∑ l ∈ P_all, ((typeIFinset l X).card : ℝ)) +
        (∑ l ∈ P_all, ((typeIIFinset l X).card : ℝ)) := by
      have h1 : ((squarefulTailFinset Z X).card : ℝ) ≤
          ∑ l ∈ P_all, (((typeIFinset l X).card : ℝ) + ((typeIIFinset l X).card : ℝ)) := by
        exact_mod_cast hnat
      rwa [Finset.sum_add_distrib] at h1
    have hfilt : (∑ l ∈ P_small, ((typeIFinset l X).card : ℝ)) +
        (∑ l ∈ P_large, ((typeIFinset l X).card : ℝ)) =
        ∑ l ∈ P_all, ((typeIFinset l X).card : ℝ) :=
      Finset.sum_filter_add_sum_filter_not P_all (· ≤ L₀) (fun l => ((typeIFinset l X).card : ℝ))
    linarith
  -- 1. Type-II sum over `l ∈ P_all` (`l ≥ Z + 1 ≥ 5`)
  have hsum_II : (∑ l ∈ P_all, ((typeIIFinset l X).card : ℝ)) ≤
      142020 * (X : ℝ) / (Z : ℝ) := by
    calc (∑ l ∈ P_all, ((typeIIFinset l X).card : ℝ))
        ≤ ∑ l ∈ P_all, (142020 * (X : ℝ) / (l : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun l hl => ?_
          obtain ⟨hlI, hlp⟩ := Finset.mem_filter.mp hl
          have hl5 : 5 ≤ l := by have := (Finset.mem_Icc.mp hlI).1; omega
          exact card_typeII_le hlp hl5 X
      _ ≤ ∑ l ∈ Finset.Icc (Z + 1) X, (142020 * (X : ℝ) / (l : ℝ) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => by positivity)
      _ = 142020 * (X : ℝ) * ∑ l ∈ Finset.Icc (Z + 1) X, ((1 : ℝ) / (l : ℝ) ^ 2) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
      _ ≤ 142020 * (X : ℝ) * (1 / (Z : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_tail_inv_sq_le hZ1 X) (by positivity)
      _ = 142020 * (X : ℝ) / (Z : ℝ) := by ring
  -- 2. Small-prime Type-I sum over `l ∈ P_small` (`Z < l ≤ L₀`)
  have hPsmall_sub_Z : P_small ⊆ Finset.Icc (Z + 1) X :=
    Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hPsmall_sub_L₀ : P_small ⊆ Finset.Icc 1 L₀ := by
    intro l hl
    obtain ⟨hlP, hlL⟩ := Finset.mem_filter.mp hl
    have hlZ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hlP).1).1
    exact Finset.mem_Icc.mpr ⟨by omega, hlL⟩
  have hsum_I_small : (∑ l ∈ P_small, ((typeIFinset l X).card : ℝ)) ≤
      4000 * (X : ℝ) / (Z : ℝ) + 2460 * (X : ℝ) ^ ((19 : ℝ) / 20) := by
    have hstep1 : (∑ l ∈ P_small, ((typeIFinset l X).card : ℝ)) ≤
        (∑ l ∈ P_small, (4000 * (X : ℝ) / (l : ℝ) ^ 2)) +
        (∑ l ∈ P_small, (1220 * (X : ℝ) ^ ((3 : ℝ) / 4) / (l : ℝ))) +
        (∑ l ∈ P_small, (20 * (X : ℝ) ^ ((1 : ℝ) / 2))) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun l hl => ?_
      have hlp : l.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hl).1).2
      exact card_typeIFinset_small_le hX hlp
    have hs1 : (∑ l ∈ P_small, (4000 * (X : ℝ) / (l : ℝ) ^ 2)) ≤ 4000 * (X : ℝ) / (Z : ℝ) := by
      calc (∑ l ∈ P_small, (4000 * (X : ℝ) / (l : ℝ) ^ 2))
          ≤ ∑ l ∈ Finset.Icc (Z + 1) X, (4000 * (X : ℝ) / (l : ℝ) ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg hPsmall_sub_Z (fun _ _ _ => by positivity)
        _ = 4000 * (X : ℝ) * ∑ l ∈ Finset.Icc (Z + 1) X, ((1 : ℝ) / (l : ℝ) ^ 2) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
        _ ≤ 4000 * (X : ℝ) * (1 / (Z : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_tail_inv_sq_le hZ1 X) (by positivity)
        _ = 4000 * (X : ℝ) / (Z : ℝ) := by ring
    have hs2 : (∑ l ∈ P_small, (1220 * (X : ℝ) ^ ((3 : ℝ) / 4) / (l : ℝ))) ≤
        2440 * (X : ℝ) ^ ((19 : ℝ) / 20) := by
      have hsqrt_le : Real.sqrt (L₀ : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 5) := by
        calc Real.sqrt (L₀ : ℝ)
            = (L₀ : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow _
          _ ≤ ((X : ℝ) ^ ((2 : ℝ) / 5)) ^ ((1 : ℝ) / 2) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) hL₀_le (by norm_num)
          _ = (X : ℝ) ^ ((1 : ℝ) / 5) := by rw [← Real.rpow_mul hX_pos.le]; norm_num
      calc (∑ l ∈ P_small, (1220 * (X : ℝ) ^ ((3 : ℝ) / 4) / (l : ℝ)))
          ≤ ∑ l ∈ Finset.Icc 1 L₀, (1220 * (X : ℝ) ^ ((3 : ℝ) / 4) / (l : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hPsmall_sub_L₀ (fun _ _ _ => by positivity)
        _ = 1220 * (X : ℝ) ^ ((3 : ℝ) / 4) * ∑ l ∈ Finset.Icc 1 L₀, ((1 : ℝ) / (l : ℝ)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
        _ ≤ 1220 * (X : ℝ) ^ ((3 : ℝ) / 4) * (2 * Real.sqrt (L₀ : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_inv_Icc_le_two_sqrt L₀) (by positivity)
        _ ≤ 1220 * (X : ℝ) ^ ((3 : ℝ) / 4) * (2 * (X : ℝ) ^ ((1 : ℝ) / 5)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 2440 * ((X : ℝ) ^ ((3 : ℝ) / 4) * (X : ℝ) ^ ((1 : ℝ) / 5)) := by ring
        _ = 2440 * (X : ℝ) ^ ((19 : ℝ) / 20) := by
            rw [← Real.rpow_add hX_pos]; norm_num
    have hs3 : (∑ _l ∈ P_small, (20 * (X : ℝ) ^ ((1 : ℝ) / 2))) ≤
        20 * (X : ℝ) ^ ((19 : ℝ) / 20) := by
      have hcard_L₀ : P_small.card ≤ L₀ := by
        calc P_small.card ≤ (Finset.Icc 1 L₀).card := Finset.card_le_card hPsmall_sub_L₀
          _ = L₀ := by rw [Nat.card_Icc]; omega
      have hcard_R : (P_small.card : ℝ) ≤ (X : ℝ) ^ ((2 : ℝ) / 5) :=
        le_trans (by exact_mod_cast hcard_L₀) hL₀_le
      rw [Finset.sum_const, nsmul_eq_mul]
      calc (P_small.card : ℝ) * (20 * (X : ℝ) ^ ((1 : ℝ) / 2))
          ≤ (X : ℝ) ^ ((2 : ℝ) / 5) * (20 * (X : ℝ) ^ ((1 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_right hcard_R (by positivity)
        _ = 20 * ((X : ℝ) ^ ((2 : ℝ) / 5) * (X : ℝ) ^ ((1 : ℝ) / 2)) := by ring
        _ = 20 * (X : ℝ) ^ ((9 : ℝ) / 10) := by rw [← Real.rpow_add hX_pos]; norm_num
        _ ≤ 20 * (X : ℝ) ^ ((19 : ℝ) / 20) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)) (by norm_num)
    linarith
  -- 3. Large-prime Type-I sum over `l ∈ P_large` (`L₀ < l ≤ X`)
  have hPlarge_sub : P_large ⊆ Finset.Icc (L₀ + 1) X := by
    intro l hl
    obtain ⟨hlP, hgt⟩ := Finset.mem_filter.mp hl
    have hlX := (Finset.mem_Icc.mp (Finset.mem_filter.mp hlP).1).2
    exact Finset.mem_Icc.mpr ⟨by omega, hlX⟩
  have hsum_I_large : (∑ l ∈ P_large, ((typeIFinset l X).card : ℝ)) ≤
      36 * (X : ℝ) ^ ((19 : ℝ) / 20) := by
    have hstep1 : (∑ l ∈ P_large, ((typeIFinset l X).card : ℝ)) ≤
        (∑ l ∈ P_large, (6 * (X : ℝ) ^ ((7 : ℝ) / 4) / (l : ℝ) ^ 3)) +
        (∑ l ∈ P_large, (6 * (X : ℝ) ^ ((5 : ℝ) / 4) / (l : ℝ) ^ 2)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun l hl => ?_
      have hlp : l.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hl).1).2
      exact card_typeI_large_le hX hlp
    have hl1 : (∑ l ∈ P_large, (6 * (X : ℝ) ^ ((7 : ℝ) / 4) / (l : ℝ) ^ 3)) ≤
        24 * (X : ℝ) ^ ((19 : ℝ) / 20) := by
      have hL₀_sq_lo : (1 / 4 : ℝ) * (X : ℝ) ^ ((4 : ℝ) / 5) ≤ (L₀ : ℝ) ^ 2 := by
        have hsq : ((1 / 2 : ℝ) * (X : ℝ) ^ ((2 : ℝ) / 5)) ^ 2 ≤ (L₀ : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hL₀_lo 2
        have hrew : ((1 / 2 : ℝ) * (X : ℝ) ^ ((2 : ℝ) / 5)) ^ 2 =
            (1 / 4 : ℝ) * (X : ℝ) ^ ((4 : ℝ) / 5) := by
          rw [mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ ((2 : ℝ) / 5)) 2,
            ← Real.rpow_mul hX_pos.le]
          norm_num
        rwa [hrew] at hsq
      have hdiv1 : 6 * (X : ℝ) ^ ((7 : ℝ) / 4) * (1 / (L₀ : ℝ) ^ 2) ≤
          24 * (X : ℝ) ^ ((19 : ℝ) / 20) := by
        rw [mul_one_div, div_le_iff₀ (sq_pos_of_pos hL₀_pos)]
        calc 6 * (X : ℝ) ^ ((7 : ℝ) / 4)
            = 24 * (X : ℝ) ^ ((19 : ℝ) / 20) * ((1 / 4 : ℝ) * (X : ℝ) ^ ((4 : ℝ) / 5)) := by
              have : (X : ℝ) ^ ((19 : ℝ) / 20) * (X : ℝ) ^ ((4 : ℝ) / 5) =
                  (X : ℝ) ^ ((7 : ℝ) / 4) := by rw [← Real.rpow_add hX_pos]; norm_num
              linarith
          _ ≤ 24 * (X : ℝ) ^ ((19 : ℝ) / 20) * (L₀ : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left hL₀_sq_lo (by positivity)
      calc (∑ l ∈ P_large, (6 * (X : ℝ) ^ ((7 : ℝ) / 4) / (l : ℝ) ^ 3))
          ≤ ∑ l ∈ Finset.Icc (L₀ + 1) X, (6 * (X : ℝ) ^ ((7 : ℝ) / 4) / (l : ℝ) ^ 3) :=
            Finset.sum_le_sum_of_subset_of_nonneg hPlarge_sub (fun _ _ _ => by positivity)
        _ = 6 * (X : ℝ) ^ ((7 : ℝ) / 4) * ∑ l ∈ Finset.Icc (L₀ + 1) X, ((1 : ℝ) / (l : ℝ) ^ 3) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
        _ ≤ 6 * (X : ℝ) ^ ((7 : ℝ) / 4) * (1 / (L₀ : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left (sum_tail_inv_cube_le hL₀_ge1 X) (by positivity)
        _ ≤ 24 * (X : ℝ) ^ ((19 : ℝ) / 20) := hdiv1
    have hl2 : (∑ l ∈ P_large, (6 * (X : ℝ) ^ ((5 : ℝ) / 4) / (l : ℝ) ^ 2)) ≤
        12 * (X : ℝ) ^ ((19 : ℝ) / 20) := by
      have hdiv2 : 6 * (X : ℝ) ^ ((5 : ℝ) / 4) * (1 / (L₀ : ℝ)) ≤
          12 * (X : ℝ) ^ ((19 : ℝ) / 20) := by
        rw [mul_one_div, div_le_iff₀ hL₀_pos]
        have hexp : (X : ℝ) ^ ((17 : ℝ) / 20) ≤ (X : ℝ) ^ ((19 : ℝ) / 20) :=
          Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
        calc 6 * (X : ℝ) ^ ((5 : ℝ) / 4)
            = 12 * (X : ℝ) ^ ((17 : ℝ) / 20) * ((1 / 2 : ℝ) * (X : ℝ) ^ ((2 : ℝ) / 5)) := by
              have : (X : ℝ) ^ ((17 : ℝ) / 20) * (X : ℝ) ^ ((2 : ℝ) / 5) =
                  (X : ℝ) ^ ((5 : ℝ) / 4) := by rw [← Real.rpow_add hX_pos]; norm_num
              linarith
          _ ≤ 12 * (X : ℝ) ^ ((19 : ℝ) / 20) * ((1 / 2 : ℝ) * (X : ℝ) ^ ((2 : ℝ) / 5)) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ ≤ 12 * (X : ℝ) ^ ((19 : ℝ) / 20) * (L₀ : ℝ) :=
              mul_le_mul_of_nonneg_left hL₀_lo (by positivity)
      calc (∑ l ∈ P_large, (6 * (X : ℝ) ^ ((5 : ℝ) / 4) / (l : ℝ) ^ 2))
          ≤ ∑ l ∈ Finset.Icc (L₀ + 1) X, (6 * (X : ℝ) ^ ((5 : ℝ) / 4) / (l : ℝ) ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg hPlarge_sub (fun _ _ _ => by positivity)
        _ = 6 * (X : ℝ) ^ ((5 : ℝ) / 4) * ∑ l ∈ Finset.Icc (L₀ + 1) X, ((1 : ℝ) / (l : ℝ) ^ 2) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
        _ ≤ 6 * (X : ℝ) ^ ((5 : ℝ) / 4) * (1 / (L₀ : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_tail_inv_sq_le hL₀_ge1 X) (by positivity)
        _ ≤ 12 * (X : ℝ) ^ ((19 : ℝ) / 20) := hdiv2
    linarith
  have hcomb : 142020 * (X : ℝ) / (Z : ℝ) + 4000 * (X : ℝ) / (Z : ℝ) ≤
      150000 * (X : ℝ) / (Z : ℝ) := by
    have : 142020 * (X : ℝ) / (Z : ℝ) + 4000 * (X : ℝ) / (Z : ℝ) =
        146020 * (X : ℝ) / (Z : ℝ) := by ring
    rw [this]
    exact div_le_div_of_nonneg_right (by linarith) hZ_pos.le
  have hX19_nn : 0 ≤ (X : ℝ) ^ ((19 : ℝ) / 20) := by positivity
  linarith

/-- **Epsilon-cutoff squareful tail corollary**: for every `ε > 0`, there exist a prime cutoff
`Z ≥ 4` and a threshold `X₀ ≥ 1` such that `#(squarefulTailFinset Z X) ≤ ε * X` for all `X ≥ X₀`. -/
theorem exists_Z_squarefulTail_le {ε : ℝ} (hε : 0 < ε) :
    ∃ Z : ℕ, 4 ≤ Z ∧ ∃ X₀ : ℕ, 1 ≤ X₀ ∧
      ∀ X : ℕ, X₀ ≤ X → ((squarefulTailFinset Z X).card : ℝ) ≤ ε * (X : ℝ) := by
  let Z : ℕ := max 4 (Nat.ceil (300000 / ε) + 1)
  have hZ4 : 4 ≤ Z := le_max_left _ _
  have hZ_pos : (0 : ℝ) < (Z : ℝ) := by positivity
  have hZ_gt : 300000 / ε ≤ (Z : ℝ) := by
    have h1 : Nat.ceil (300000 / ε) ≤ Z :=
      le_trans (Nat.le_succ _) (le_max_right _ _)
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  have hZ_half : 150000 / (Z : ℝ) ≤ ε / 2 := by
    rw [div_le_div_iff₀ hZ_pos (by norm_num)]
    have h2 : 300000 ≤ (Z : ℝ) * ε := (div_le_iff₀ hε).mp hZ_gt
    linarith
  let B : ℝ := max 1 (5000 / ε)
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hB_ge : 5000 / ε ≤ B := le_max_right _ _
  let X₀ : ℕ := max 1 (Nat.ceil (B ^ (20 : ℕ)))
  have hX₀_ge1 : 1 ≤ X₀ := le_max_left _ _
  refine ⟨Z, hZ4, X₀, hX₀_ge1, fun X hXX₀ => ?_⟩
  have hX1 : 1 ≤ X := le_trans hX₀_ge1 hXX₀
  have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
  have hmain := card_squarefulTailFinset_le hZ4 hX1
  have hterm1 : 150000 * (X : ℝ) / (Z : ℝ) ≤ (ε / 2) * (X : ℝ) := by
    calc 150000 * (X : ℝ) / (Z : ℝ)
        = (150000 / (Z : ℝ)) * (X : ℝ) := by ring
      _ ≤ (ε / 2) * (X : ℝ) := mul_le_mul_of_nonneg_right hZ_half hX_pos.le
  have hBX : B ^ (20 : ℕ) ≤ (X : ℝ) := by
    have h1 : Nat.ceil (B ^ (20 : ℕ)) ≤ X := le_trans (le_max_right _ _) hXX₀
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  have hB_rpow : B ≤ (X : ℝ) ^ ((1 : ℝ) / 20) := by
    have hr := Real.rpow_le_rpow (by positivity) hBX (show (0 : ℝ) ≤ (1 : ℝ) / 20 by norm_num)
    have hrew : (B ^ (20 : ℕ)) ^ ((1 : ℝ) / 20) = B := by
      rw [← Real.rpow_natCast B 20, ← Real.rpow_mul hB_pos.le]
      norm_num
    rwa [hrew] at hr
  have h2500 : 2500 ≤ (ε / 2) * (X : ℝ) ^ ((1 : ℝ) / 20) := by
    have h5000 : 5000 ≤ (X : ℝ) ^ ((1 : ℝ) / 20) * ε :=
      (div_le_iff₀ hε).mp (le_trans hB_ge hB_rpow)
    linarith
  have hterm2 : 2500 * (X : ℝ) ^ ((19 : ℝ) / 20) ≤ (ε / 2) * (X : ℝ) := by
    calc 2500 * (X : ℝ) ^ ((19 : ℝ) / 20)
        ≤ ((ε / 2) * (X : ℝ) ^ ((1 : ℝ) / 20)) * (X : ℝ) ^ ((19 : ℝ) / 20) :=
          mul_le_mul_of_nonneg_right h2500 (by positivity)
      _ = (ε / 2) * ((X : ℝ) ^ ((1 : ℝ) / 20) * (X : ℝ) ^ ((19 : ℝ) / 20)) := by ring
      _ = (ε / 2) * (X : ℝ) := by
          rw [← Real.rpow_add hX_pos]
          norm_num
  linarith

end TruthMines.Core.NumberTheory.ClassGroups
