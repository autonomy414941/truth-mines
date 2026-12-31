/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.Perfect
public import TruthMines.Core.Dynamics.CircleRotation.PeriodicOrbits
import Mathlib.Topology.Order.MonotoneContinuity

set_option autoImplicit false

/-!
# Poincaré's Semiconjugacy, Unique Minimal Set, and Classification for Irrational Rotation Number

This module establishes Poincaré's classification theorem for orientation-preserving circle
homeomorphisms with irrational rotation number (Katok–Hasselblatt 1995, Theorem 11.2.7 and
Corollary 11.2.8; de Melo–van Strien 1993, Chapter I, §1; Brin–Stuck 2002, §7.1 (Prop. 7.1.7, Thm. 7.1.9)), resolving the
continuous-semiconjugacy TODO left open in Mathlib's
`Mathlib.Dynamics.Circle.RotationNumber.TranslationNumber`:

* `zpow_add_lt_zpow_add_iff`, `zpow_add_le_zpow_add_iff`, `zpow_add_eq_zpow_add_iff`
  (**Poincaré Orbit Order Preservation**): for `Irrational τ(F)`, the lifted orbit
  `{(F^m) x + k | m, k : ℤ}` is strictly order-isomorphic to `{m * τ(F) + k | m, k : ℤ}`.
* `dense_tail_nat_nsmul_add_of_irrational`: every forward tail orbit `{w + n • α | n ≥ N}` of an
  irrational rotation on `AddCircle (1 : ℝ)` is dense.
* `continuous_of_semiconj_irrational`, `surjective_of_semiconj_irrational`, and
  `semiconj_unique_up_to_const`: any monotone degree-`1` semiconjugacy `H : CircleDeg1Lift` from
  `F` to translation by an irrational `τ(F)` is automatically **continuous**, **surjective**, and
  **unique up to an additive constant**.
* `exists_continuous_semiconj_translation` and `exists_continuous_surjective_semiconj_rotation`
  (**Poincaré's Semiconjugacy Theorem**, Katok–Hasselblatt Theorem 11.2.7): existence of a
  continuous, monotone, surjective degree-`1` map `H : CircleDeg1Lift` satisfying
  `H (F x) = H x + τ(F)` and its continuous surjective descent `h : C(AddCircle 1, AddCircle 1)`
  satisfying `h (f z) = h z + ρ(f)`.
* `omegaLimit_eq_nonFlatSet`, `omegaLimit_eq_omegaLimit_of_irrational`, `minimalSet`,
  `minimalSet_nonempty`, `minimalSet_isClosed`, `minimalSet_invariant`,
  `minimalSet_subset_of_isClosed_invariant`, `minimalSet_perfect`, and
  `minimalSet_eq_univ_or_cantor` (**Unique Minimal Set & Cantor/Circle Dichotomy**): every point
  `z : AddCircle (1 : ℝ)` shares the exact same `ω`-limit set `Ω(f)`, which is the unique minimal
  nonempty closed `f`-invariant subset of `AddCircle (1 : ℝ)`, is perfect, and is either the
  entire circle `Set.univ` or a compact, perfect, nowhere-dense, totally disconnected (Cantor)
  subset of `AddCircle (1 : ℝ)`.
* `tfae_minimal_conj_irrational_rotation` and
  `exists_orientationPreserving_conj_rotation_of_dense_orbit` (**Poincaré's Topological Conjugacy
  Theorem**, Katok–Hasselblatt Corollary 11.2.8): equivalence between existence of a dense forward
  orbit, minimality, `Ω(f) = Set.univ`, strict monotonicity of `H`, and topological conjugacy of
  `f` to the rigid irrational rotation `z ↦ z + ρ(f)` by an orientation-preserving circle
  homeomorphism `AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ)`.
-/

@[expose] public section

open Filter Set Function
open scoped Topology omegaLimit

namespace TruthMines.Core.Dynamics.CircleRotation

/-! ### Poincaré Orbit Order Preservation -/

/-- For an irrational translation number `τ(F)`, `(F^m) x < x + k ↔ m * τ(F) < k` for every
`x : ℝ` and all `m, k : ℤ`. -/
theorem zpow_lt_add_int_iff (F : CircleDeg1Liftˣ)
    (hτ : Irrational (F : CircleDeg1Lift).translationNumber) (x : ℝ) (m k : ℤ) :
    ((F ^ m : CircleDeg1Liftˣ) : CircleDeg1Lift) x < x + k ↔
      (m : ℝ) * (F : CircleDeg1Lift).translationNumber < k := by
  by_cases hm : m = 0
  · subst hm
    simp
  · have hne : (m : ℝ) * (F : CircleDeg1Lift).translationNumber ≠ k := by
      intro heq
      apply hτ
      refine ⟨(k : ℚ) / m, ?_⟩
      have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
      rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast, div_eq_iff hmR, mul_comm]
      exact heq.symm
    have hτm : ((F ^ m : CircleDeg1Liftˣ) : CircleDeg1Lift).translationNumber =
        (m : ℝ) * (F : CircleDeg1Lift).translationNumber :=
      CircleDeg1Lift.translationNumber_zpow F m
    constructor
    · intro hlt
      rcases lt_or_gt_of_ne hne with h | h
      · exact h
      · exfalso
        have hgt : x + k < ((F ^ m : CircleDeg1Liftˣ) : CircleDeg1Lift) x :=
          ((F ^ m : CircleDeg1Liftˣ) : CircleDeg1Lift).lt_map_of_int_lt_translationNumber
            (hτm.symm ▸ h) x
        linarith
    · intro hlt
      exact ((F ^ m : CircleDeg1Liftˣ) : CircleDeg1Lift).map_lt_of_translationNumber_lt_int
        (hτm.symm ▸ hlt) x

/-- **Poincaré Orbit Order Preservation** (strict inequality): for `Irrational τ(F)` and any
`x : ℝ`, `(F^m₁) x + k₁ < (F^m₂) x + k₂ ↔ m₁ * τ(F) + k₁ < m₂ * τ(F) + k₂`. -/
theorem zpow_add_lt_zpow_add_iff (F : CircleDeg1Liftˣ)
    (hτ : Irrational (F : CircleDeg1Lift).translationNumber) (x : ℝ) (m₁ m₂ k₁ k₂ : ℤ) :
    ((F ^ m₁ : CircleDeg1Liftˣ) : CircleDeg1Lift) x + k₁ <
        ((F ^ m₂ : CircleDeg1Liftˣ) : CircleDeg1Lift) x + k₂ ↔
      (m₁ : ℝ) * (F : CircleDeg1Lift).translationNumber + k₁ <
        (m₂ : ℝ) * (F : CircleDeg1Lift).translationNumber + k₂ := by
  have hmono : StrictMono ((F ^ (-m₂) : CircleDeg1Liftˣ) : ℝ → ℝ) :=
    strictMono_of_units (F ^ (-m₂))
  have h1 : ((F ^ m₁ : CircleDeg1Liftˣ) : CircleDeg1Lift) x + k₁ <
        ((F ^ m₂ : CircleDeg1Liftˣ) : CircleDeg1Lift) x + k₂ ↔
      ((F ^ (-m₂) : CircleDeg1Liftˣ) : CircleDeg1Lift)
          (((F ^ m₁ : CircleDeg1Liftˣ) : CircleDeg1Lift) x + k₁) <
        ((F ^ (-m₂) : CircleDeg1Liftˣ) : CircleDeg1Lift)
          (((F ^ m₂ : CircleDeg1Liftˣ) : CircleDeg1Lift) x + k₂) :=
    hmono.lt_iff_lt.symm
  rw [h1, ((F ^ (-m₂) : CircleDeg1Liftˣ) : CircleDeg1Lift).map_add_int,
    ((F ^ (-m₂) : CircleDeg1Liftˣ) : CircleDeg1Lift).map_add_int]
  have hlhs : ((F ^ (-m₂) : CircleDeg1Liftˣ) : CircleDeg1Lift)
      (((F ^ m₁ : CircleDeg1Liftˣ) : CircleDeg1Lift) x) =
      ((F ^ (m₁ - m₂) : CircleDeg1Liftˣ) : CircleDeg1Lift) x := by
    have hmul : (F ^ (-m₂) : CircleDeg1Liftˣ) * (F ^ m₁ : CircleDeg1Liftˣ) = F ^ (m₁ - m₂) := by
      rw [← zpow_add, neg_add_eq_sub]
    rw [← hmul]
    rfl
  have hrhs : ((F ^ (-m₂) : CircleDeg1Liftˣ) : CircleDeg1Lift)
      (((F ^ m₂ : CircleDeg1Liftˣ) : CircleDeg1Lift) x) = x := by
    have hmul : (F ^ (-m₂) : CircleDeg1Liftˣ) * (F ^ m₂ : CircleDeg1Liftˣ) = 1 := by
      rw [← zpow_add, neg_add_cancel, zpow_zero]
    rw [← CircleDeg1Lift.mul_apply, ← Units.val_mul, hmul]
    rfl
  rw [hlhs, hrhs]
  have hsub : ((F ^ (m₁ - m₂) : CircleDeg1Liftˣ) : CircleDeg1Lift) x + k₁ < x + k₂ ↔
      ((F ^ (m₁ - m₂) : CircleDeg1Liftˣ) : CircleDeg1Lift) x < x + ((k₂ - k₁ : ℤ) : ℝ) := by
    push_cast
    constructor <;> intro h <;> linarith
  rw [hsub, zpow_lt_add_int_iff F hτ x (m₁ - m₂) (k₂ - k₁)]
  push_cast
  constructor <;> intro h <;> linarith

theorem zpow_add_le_zpow_add_iff (F : CircleDeg1Liftˣ)
    (hτ : Irrational (F : CircleDeg1Lift).translationNumber) (x : ℝ) (m₁ m₂ k₁ k₂ : ℤ) :
    ((F ^ m₁ : CircleDeg1Liftˣ) : CircleDeg1Lift) x + k₁ ≤
        ((F ^ m₂ : CircleDeg1Liftˣ) : CircleDeg1Lift) x + k₂ ↔
      (m₁ : ℝ) * (F : CircleDeg1Lift).translationNumber + k₁ ≤
        (m₂ : ℝ) * (F : CircleDeg1Lift).translationNumber + k₂ := by
  rw [← not_lt, ← not_lt, zpow_add_lt_zpow_add_iff F hτ x m₂ m₁ k₂ k₁]

theorem zpow_add_eq_zpow_add_iff (F : CircleDeg1Liftˣ)
    (hτ : Irrational (F : CircleDeg1Lift).translationNumber) (x : ℝ) (m₁ m₂ k₁ k₂ : ℤ) :
    ((F ^ m₁ : CircleDeg1Liftˣ) : CircleDeg1Lift) x + k₁ =
        ((F ^ m₂ : CircleDeg1Liftˣ) : CircleDeg1Lift) x + k₂ ↔
      m₁ = m₂ ∧ k₁ = k₂ := by
  constructor
  · intro heq
    have hle1 := (zpow_add_le_zpow_add_iff F hτ x m₁ m₂ k₁ k₂).mp heq.le
    have hle2 := (zpow_add_le_zpow_add_iff F hτ x m₂ m₁ k₂ k₁).mp heq.ge
    have heqR : ((m₁ - m₂ : ℤ) : ℝ) * (F : CircleDeg1Lift).translationNumber = ((k₂ - k₁ : ℤ) : ℝ) := by
      push_cast; linarith
    by_cases hm : m₁ = m₂
    · subst hm
      have hk : ((k₂ - k₁ : ℤ) : ℝ) = 0 := by simpa using heqR.symm
      have hkZ : k₂ - k₁ = 0 := by exact_mod_cast hk
      exact ⟨rfl, by omega⟩
    · exfalso
      apply hτ
      refine ⟨((k₂ - k₁ : ℤ) : ℚ) / ((m₁ - m₂ : ℤ) : ℚ), ?_⟩
      have hne : ((m₁ - m₂ : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (sub_ne_zero.mpr hm)
      rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast, div_eq_iff hne, mul_comm]
      exact heqR.symm
  · rintro ⟨rfl, rfl⟩
    rfl

/-! ### Forward-orbit density for irrational rotations on `AddCircle (1 : ℝ)` -/

private lemma exists_pos_nat_norm_nsmul_lt {α : ℝ} (hα : Irrational α) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, 0 < k ∧ 0 < ‖k • (α : AddCircle (1 : ℝ))‖ ∧ ‖k • (α : AddCircle (1 : ℝ))‖ < ε := by
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
  have hMpos : 0 < M + 1 := Nat.succ_pos M
  set N : ℕ := M + 1
  have hNinv : (1 : ℝ) / N < ε := by simpa [N] using hM
  have hNposR : (0 : ℝ) < N := Nat.cast_pos.mpr hMpos
  -- Pigeonhole on the `N + 1` fractional parts `{j * α} ∈ [0, 1)` mapped into `N` equal subintervals.
  let bucket : Fin (N + 1) → Fin N := fun j =>
    ⟨Nat.floor ((N : ℝ) * Int.fract ((j.val : ℝ) * α)), by
      have hlt : (N : ℝ) * Int.fract ((j.val : ℝ) * α) < (N : ℝ) := by
        have h1 : Int.fract ((j.val : ℝ) * α) < 1 := Int.fract_lt_one _
        nlinarith
      exact (Nat.floor_lt (mul_nonneg hNposR.le (Int.fract_nonneg _))).mpr hlt⟩
  have hcard : Fintype.card (Fin N) < Fintype.card (Fin (N + 1)) := by simp
  obtain ⟨i, j, hij, hbuck⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket hcard
  wlog hlt_ij : i.val < j.val generalizing i j
  · exact this j i hij.symm hbuck.symm (lt_of_le_of_ne (not_lt.mp hlt_ij) (Fin.val_ne_of_ne hij.symm))
  set k : ℕ := j.val - i.val
  have hk_pos : 0 < k := Nat.sub_pos_of_lt hlt_ij
  have hsame : Nat.floor ((N : ℝ) * Int.fract ((i.val : ℝ) * α)) =
      Nat.floor ((N : ℝ) * Int.fract ((j.val : ℝ) * α)) :=
    congrArg Fin.val hbuck
  set b : ℕ := Nat.floor ((N : ℝ) * Int.fract ((i.val : ℝ) * α))
  have hi_lo : (b : ℝ) ≤ (N : ℝ) * Int.fract ((i.val : ℝ) * α) :=
    Nat.floor_le (mul_nonneg hNposR.le (Int.fract_nonneg _))
  have hi_hi : (N : ℝ) * Int.fract ((i.val : ℝ) * α) < (b : ℝ) + 1 := Nat.lt_floor_add_one _
  have hj_lo : (b : ℝ) ≤ (N : ℝ) * Int.fract ((j.val : ℝ) * α) := by
    rw [hsame]; exact Nat.floor_le (mul_nonneg hNposR.le (Int.fract_nonneg _))
  have hj_hi : (N : ℝ) * Int.fract ((j.val : ℝ) * α) < (b : ℝ) + 1 := by
    rw [hsame]; exact Nat.lt_floor_add_one _
  have hdiff_lt : |Int.fract ((j.val : ℝ) * α) - Int.fract ((i.val : ℝ) * α)| < 1 / N := by
    rw [abs_lt]
    have h1 : -1 < (N : ℝ) * (Int.fract ((j.val : ℝ) * α) - Int.fract ((i.val : ℝ) * α)) := by
      linarith
    have h2 : (N : ℝ) * (Int.fract ((j.val : ℝ) * α) - Int.fract ((i.val : ℝ) * α)) < 1 := by
      linarith
    constructor
    · rw [← neg_div, div_lt_iff₀ hNposR]; linarith
    · rw [div_eq_mul_inv, lt_mul_inv_iff₀ hNposR]; linarith
  have hcoe_eq : k • (α : AddCircle (1 : ℝ)) =
      ((Int.fract ((j.val : ℝ) * α) - Int.fract ((i.val : ℝ) * α) : ℝ) : AddCircle (1 : ℝ)) := by
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
    have hkcast : (k : ℝ) * α = (j.val : ℝ) * α - (i.val : ℝ) * α := by
      have : (k : ℝ) = (j.val : ℝ) - (i.val : ℝ) := Nat.cast_sub hlt_ij.le
      rw [this]; ring
    rw [hkcast, Int.fract, Int.fract]
    have hsub : (j.val : ℝ) * α - (i.val : ℝ) * α =
        ((j.val : ℝ) * α - ⌊(j.val : ℝ) * α⌋ - ((i.val : ℝ) * α - ⌊(i.val : ℝ) * α⌋)) +
          (((⌊(j.val : ℝ) * α⌋ - ⌊(i.val : ℝ) * α⌋ : ℤ) : ℝ)) := by
      push_cast; ring
    rw [hsub, AddCircle.coe_add]
    have hint0 : ((((⌊(j.val : ℝ) * α⌋ - ⌊(i.val : ℝ) * α⌋ : ℤ) : ℝ)) : AddCircle (1 : ℝ)) = 0 := by
      rw [AddCircle.coe_eq_zero_iff]
      exact ⟨⌊(j.val : ℝ) * α⌋ - ⌊(i.val : ℝ) * α⌋, by simp⟩
    rw [hint0, add_zero]
  have hnorm_le : ‖k • (α : AddCircle (1 : ℝ))‖ ≤
      |Int.fract ((j.val : ℝ) * α) - Int.fract ((i.val : ℝ) * α)| := by
    rw [hcoe_eq]
    have h1 := AddCircle.norm_eq (p := (1 : ℝ))
      (x := Int.fract ((j.val : ℝ) * α) - Int.fract ((i.val : ℝ) * α))
    rw [h1]
    simp only [inv_one, one_mul, mul_one]
    have h0 := round_le (Int.fract ((j.val : ℝ) * α) - Int.fract ((i.val : ℝ) * α)) 0
    simpa using h0
  have hne_zero : k • (α : AddCircle (1 : ℝ)) ≠ 0 := by
    intro h0
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul, AddCircle.coe_eq_zero_iff] at h0
    obtain ⟨m, hm⟩ := h0
    simp only [zsmul_eq_mul, mul_one] at hm
    apply hα
    refine ⟨(m : ℚ) / k, ?_⟩
    have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
    rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, div_eq_iff hkR, mul_comm]
    exact hm
  exact ⟨k, hk_pos, norm_pos_iff.mpr hne_zero, lt_of_le_of_lt hnorm_le (lt_trans hdiff_lt hNinv)⟩

/-- Every forward tail `{w + n • (α : AddCircle 1) | n ≥ N}` of an irrational rotation on
`AddCircle (1 : ℝ)` is dense in `AddCircle (1 : ℝ)`. -/
theorem dense_tail_nat_nsmul_add_of_irrational {α : ℝ} (hα : Irrational α)
    (w : AddCircle (1 : ℝ)) (N : ℕ) :
    Dense {u : AddCircle (1 : ℝ) | ∃ n : ℕ, N ≤ n ∧ u = w + n • (α : AddCircle (1 : ℝ))} := by
  rw [Metric.dense_iff]
  intro u ε hε
  obtain ⟨k, hk_pos, hnorm_pos, hnorm_lt⟩ := exists_pos_nat_norm_nsmul_lt hα hε
  set β : ℝ := (k : ℝ) * α - (round ((k : ℝ) * α) : ℝ)
  have hβ_coe : (β : AddCircle (1 : ℝ)) = k • (α : AddCircle (1 : ℝ)) := by
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
    change (((k : ℝ) * α - (round ((k : ℝ) * α) : ℝ) : ℝ) : AddCircle (1 : ℝ)) = _
    rw [AddCircle.coe_sub]
    have hr0 : ((round ((k : ℝ) * α) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [AddCircle.coe_eq_zero_iff]
      exact ⟨round ((k : ℝ) * α), by simp⟩
    rw [hr0, sub_zero]
  have hβ_abs : |β| = ‖k • (α : AddCircle (1 : ℝ))‖ := by
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul, AddCircle.norm_eq]
    simp [β]
  have hβ_ne : β ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hβ_abs
    linarith
  have hβ_lt : |β| < ε := hβ_abs ▸ hnorm_lt
  obtain ⟨x₀, hx₀⟩ := QuotientAddGroup.mk_surjective (w + N • (α : AddCircle (1 : ℝ)))
  obtain ⟨y₀, hy₀⟩ := QuotientAddGroup.mk_surjective u
  -- Walk from `x₀` in forward steps of `β` to land within `|β| < ε` of an integer shift of `y₀`.
  have hstep : ∃ m : ℕ, ∃ r : ℤ, |x₀ + (m : ℝ) * β - (y₀ + r)| < ε := by
    rcases lt_or_gt_of_ne hβ_ne with hβ_neg | hβ_pos
    · set r : ℤ := ⌊x₀ - y₀⌋
      have hy_le : y₀ + r ≤ x₀ := by linarith [Int.floor_le (x₀ - y₀)]
      have hpos : 0 < -β := neg_pos.mpr hβ_neg
      set m : ℕ := Nat.floor ((x₀ - (y₀ + r)) / (-β))
      have hm_le : (m : ℝ) ≤ (x₀ - (y₀ + r)) / (-β) :=
        Nat.floor_le (div_nonneg (by linarith) hpos.le)
      have hm_lt : (x₀ - (y₀ + r)) / (-β) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      have h1 : (m : ℝ) * (-β) ≤ x₀ - (y₀ + r) := (le_div_iff₀ hpos).mp hm_le
      have h2 : x₀ - (y₀ + r) < ((m : ℝ) + 1) * (-β) := (div_lt_iff₀ hpos).mp hm_lt
      refine ⟨m, r, ?_⟩
      rw [abs_lt]
      have habs : -β = |β| := (abs_of_neg hβ_neg).symm
      constructor <;> linarith
    · set r : ℤ := ⌈x₀ - y₀⌉
      have hx_le : x₀ ≤ y₀ + r := by linarith [Int.le_ceil (x₀ - y₀)]
      set m : ℕ := Nat.floor (((y₀ + r) - x₀) / β)
      have hm_le : (m : ℝ) ≤ ((y₀ + r) - x₀) / β :=
        Nat.floor_le (div_nonneg (by linarith) hβ_pos.le)
      have hm_lt : ((y₀ + r) - x₀) / β < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      have h1 : (m : ℝ) * β ≤ (y₀ + r) - x₀ := (le_div_iff₀ hβ_pos).mp hm_le
      have h2 : (y₀ + r) - x₀ < ((m : ℝ) + 1) * β := (div_lt_iff₀ hβ_pos).mp hm_lt
      refine ⟨m, r, ?_⟩
      rw [abs_lt]
      have habs : β = |β| := (abs_of_pos hβ_pos).symm
      constructor <;> linarith
  obtain ⟨m, r, hclose⟩ := hstep
  refine ⟨w + (N + m * k) • (α : AddCircle (1 : ℝ)), ?_, ⟨N + m * k, Nat.le_add_right N _, rfl⟩⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have hpoint : w + (N + m * k) • (α : AddCircle (1 : ℝ)) = ((x₀ + (m : ℝ) * β : ℝ) : AddCircle (1 : ℝ)) := by
    rw [add_nsmul, ← add_assoc, ← hx₀, mul_comm m k, mul_nsmul, ← hβ_coe, ← AddCircle.coe_nsmul,
      nsmul_eq_mul, AddCircle.coe_add]
  have hu_eq : u = ((y₀ + r : ℝ) : AddCircle (1 : ℝ)) := by
    rw [← hy₀, AddCircle.coe_add]
    have hr0 : ((r : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [AddCircle.coe_eq_zero_iff]; exact ⟨r, by simp⟩
    rw [hr0, add_zero]
  rw [hpoint, hu_eq, ← AddCircle.coe_sub]
  have hnorm_le : ‖((x₀ + (m : ℝ) * β - (y₀ + r) : ℝ) : AddCircle (1 : ℝ))‖ ≤
      |x₀ + (m : ℝ) * β - (y₀ + r)| := by
    rw [AddCircle.norm_eq]
    simp only [inv_one, one_mul, mul_one]
    simpa using round_le (x₀ + (m : ℝ) * β - (y₀ + r)) 0
  exact lt_of_le_of_lt hnorm_le hclose

/-! ### Automatic continuity, surjectivity, and uniqueness of monotone semiconjugacies -/

private lemma dense_pair_int_comb_of_irrational {τ : ℝ} (hτ : Irrational τ) :
    Dense (Set.range fun p : ℤ × ℤ => (p.1 : ℝ) * τ + (p.2 : ℝ)) := by
  have hd : Dense (AddSubgroup.closure ({τ, 1} : Set ℝ) : Set ℝ) := by
    rw [dense_addSubgroupClosure_pair_iff, div_one]
    exact hτ
  refine hd.mono ?_
  intro x hx
  have hsub : (AddSubgroup.closure ({τ, 1} : Set ℝ) : Set ℝ) ⊆
      Set.range fun p : ℤ × ℤ => (p.1 : ℝ) * τ + (p.2 : ℝ) := by
    let S : AddSubgroup ℝ :=
      { carrier := Set.range fun p : ℤ × ℤ => (p.1 : ℝ) * τ + (p.2 : ℝ)
        add_mem' := by
          rintro _ _ ⟨⟨m₁, k₁⟩, rfl⟩ ⟨⟨m₂, k₂⟩, rfl⟩
          exact ⟨⟨m₁ + m₂, k₁ + k₂⟩, by push_cast; ring⟩
        zero_mem' := ⟨⟨0, 0⟩, by simp⟩
        neg_mem' := by
          rintro _ ⟨⟨m, k⟩, rfl⟩
          exact ⟨⟨-m, -k⟩, by push_cast; ring⟩ }
    change (AddSubgroup.closure ({τ, 1} : Set ℝ) : Set ℝ) ⊆ (S : Set ℝ)
    rw [SetLike.coe_subset_coe, AddSubgroup.closure_le]
    intro y hy
    rcases hy with rfl | rfl
    · exact ⟨⟨1, 0⟩, by simp⟩
    · exact ⟨⟨0, 1⟩, by simp⟩
  exact hsub hx

private lemma semiconj_zpow_add_int {F : CircleDeg1Liftˣ} {H : CircleDeg1Lift} {τ : ℝ}
    (hH : ∀ x : ℝ, H (F x) = H x + τ) (x : ℝ) (m k : ℤ) :
    H (((F ^ m : CircleDeg1Liftˣ) : CircleDeg1Lift) x + k) = H x + (m : ℝ) * τ + k := by
  rw [H.map_add_int]
  congr 1
  have hinv : ∀ y : ℝ, H ((F⁻¹ : CircleDeg1Liftˣ) y) = H y - τ := by
    intro y
    have h1 := hH ((F⁻¹ : CircleDeg1Liftˣ) y)
    rw [CircleDeg1Lift.units_apply_inv_apply] at h1
    linarith
  induction m using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have hstep : ((F ^ ((n : ℤ) + 1) : CircleDeg1Liftˣ) : CircleDeg1Lift) x =
        F (((F ^ (n : ℤ) : CircleDeg1Liftˣ) : CircleDeg1Lift) x) := by
      rw [add_comm (n : ℤ) 1, zpow_add, zpow_one]
      rfl
    rw [hstep, hH, ih]
    push_cast
    ring
  | pred n ih =>
    have hstep : ((F ^ (-(n : ℤ) - 1) : CircleDeg1Liftˣ) : CircleDeg1Lift) x =
        (F⁻¹ : CircleDeg1Liftˣ) (((F ^ (-(n : ℤ)) : CircleDeg1Liftˣ) : CircleDeg1Lift) x) := by
      rw [sub_eq_add_neg, add_comm (-(n : ℤ)), zpow_add, zpow_neg_one]
      rfl
    rw [hstep, hinv, ih]
    push_cast
    ring

/-- Every monotone degree-`1` semiconjugacy from `F : CircleDeg1Liftˣ` to translation by an
irrational `τ = τ(F)` is automatically continuous. -/
theorem continuous_of_semiconj_irrational (F : CircleDeg1Liftˣ)
    (hτ : Irrational (F : CircleDeg1Lift).translationNumber)
    (H : CircleDeg1Lift)
    (hH : ∀ x : ℝ, H (F x) = H x + (F : CircleDeg1Lift).translationNumber) :
    Continuous H := by
  apply H.monotone.continuous_of_denseRange
  have hd := dense_pair_int_comb_of_irrational hτ
  have hd_shift : Dense (Set.range fun p : ℤ × ℤ =>
      H 0 + (p.1 : ℝ) * (F : CircleDeg1Lift).translationNumber + (p.2 : ℝ)) := by
    rw [Metric.dense_iff]
    intro y ε hε
    obtain ⟨u, hu_ball, ⟨p, rfl⟩⟩ := Metric.dense_iff.mp hd (y - H 0) ε hε
    refine ⟨H 0 + ((p.1 : ℝ) * (F : CircleDeg1Lift).translationNumber + (p.2 : ℝ)), ?_,
      ⟨p, by ring⟩⟩
    rw [Metric.mem_ball, Real.dist_eq] at hu_ball ⊢
    convert hu_ball using 2
    ring
  refine hd_shift.mono ?_
  rintro _ ⟨⟨m, k⟩, rfl⟩
  exact ⟨((F ^ m : CircleDeg1Liftˣ) : CircleDeg1Lift) 0 + k, semiconj_zpow_add_int hH 0 m k⟩

/-- Every monotone degree-`1` semiconjugacy from `F : CircleDeg1Liftˣ` to translation by an
irrational `τ = τ(F)` is automatically surjective. -/
theorem surjective_of_semiconj_irrational (F : CircleDeg1Liftˣ)
    (hτ : Irrational (F : CircleDeg1Lift).translationNumber)
    (H : CircleDeg1Lift)
    (hH : ∀ x : ℝ, H (F x) = H x + (F : CircleDeg1Lift).translationNumber) :
    Function.Surjective H :=
  H.continuous_iff_surjective.mp (continuous_of_semiconj_irrational F hτ H hH)

/-- **Uniqueness of the semiconjugacy up to an additive constant**: any two monotone degree-`1`
semiconjugacies from `F` to translation by irrational `τ(F)` differ by the constant `H₂ 0 - H₁ 0`. -/
theorem semiconj_unique_up_to_const (F : CircleDeg1Liftˣ)
    (hτ : Irrational (F : CircleDeg1Lift).translationNumber)
    (H₁ H₂ : CircleDeg1Lift)
    (h₁ : ∀ x : ℝ, H₁ (F x) = H₁ x + (F : CircleDeg1Lift).translationNumber)
    (h₂ : ∀ x : ℝ, H₂ (F x) = H₂ x + (F : CircleDeg1Lift).translationNumber) :
    ∀ x : ℝ, H₂ x = H₁ x + (H₂ 0 - H₁ 0) := by
  have hle : ∀ (A B : CircleDeg1Lift),
      (∀ x : ℝ, A (F x) = A x + (F : CircleDeg1Lift).translationNumber) →
      (∀ x : ℝ, B (F x) = B x + (F : CircleDeg1Lift).translationNumber) →
      ∀ x : ℝ, A x - A 0 ≤ B x - B 0 := by
    intro A B hA hB x
    by_contra hlt
    push Not at hlt
    have hd := dense_pair_int_comb_of_irrational hτ
    obtain ⟨v, hv_mem, ⟨⟨m, k⟩, rfl⟩⟩ :=
      hd.inter_open_nonempty (Set.Ioo (B x - B 0) (A x - A 0)) isOpen_Ioo
        ⟨((B x - B 0) + (A x - A 0)) / 2, by linarith, by linarith⟩
    set u : ℝ := ((F ^ m : CircleDeg1Liftˣ) : CircleDeg1Lift) 0 + k
    have hAu : A u < A x := by
      have := semiconj_zpow_add_int hA 0 m k
      linarith [hv_mem.2]
    have hBu : B x < B u := by
      have := semiconj_zpow_add_int hB 0 m k
      linarith [hv_mem.1]
    have hux : u < x := by
      by_contra h; exact absurd (A.mono (not_lt.mp h)) (not_le.mpr hAu)
    have hxu : x < u := by
      by_contra h; exact absurd (B.mono (not_lt.mp h)) (not_le.mpr hBu)
    linarith
  intro x
  have h1 := hle H₁ H₂ h₁ h₂ x
  have h2 := hle H₂ H₁ h₂ h₁ x
  linarith

/-! ### Poincaré's Continuous Monotone Semiconjugacy Theorem (Katok–Hasselblatt Thm. 11.2.7) -/

/-- **Poincaré's Semiconjugacy Theorem at the lift level** (Katok–Hasselblatt, Theorem 11.2.7):
for every unit lift `F : CircleDeg1Liftˣ` with irrational translation number `τ(F)`, there exists
a continuous, monotone, surjective degree-`1` map `H : CircleDeg1Lift` with `H 0 = 0` such that
`H (F x) = H x + τ(F)` for all `x : ℝ`. -/
theorem exists_continuous_semiconj_translation (F : CircleDeg1Liftˣ)
    (hτ : Irrational (F : CircleDeg1Lift).translationNumber) :
    ∃ H : CircleDeg1Lift, Continuous H ∧ Function.Surjective H ∧
      (∀ x : ℝ, H (F x) = H x + (F : CircleDeg1Lift).translationNumber) ∧ H 0 = 0 := by
  set τ : ℝ := (F : CircleDeg1Lift).translationNumber
  let R : CircleDeg1Liftˣ := CircleDeg1Lift.translate (Multiplicative.ofAdd τ)
  have hτeq : (F : CircleDeg1Lift).translationNumber = (R : CircleDeg1Lift).translationNumber := by
    simp [R, τ, CircleDeg1Lift.translationNumber_translate]
  obtain ⟨H₀, hH₀⟩ := CircleDeg1Lift.units_semiconj_of_translationNumber_eq hτeq
  let H : CircleDeg1Lift :=
    (CircleDeg1Lift.translate (Multiplicative.ofAdd (-H₀ 0)) : CircleDeg1Lift) * H₀
  have hHsemiconj : ∀ x : ℝ, H (F x) = H x + τ := by
    intro x
    change -H₀ 0 + H₀ (F x) = (-H₀ 0 + H₀ x) + τ
    have hx : H₀ (F x) = τ + H₀ x := hH₀ x
    linarith
  have hH0 : H 0 = 0 := by
    change -H₀ 0 + H₀ 0 = 0
    ring
  exact ⟨H, continuous_of_semiconj_irrational F hτ H hHsemiconj,
    surjective_of_semiconj_irrational F hτ H hHsemiconj, hHsemiconj, hH0⟩

/-- **Poincaré's Semiconjugacy Theorem on `AddCircle (1 : ℝ)`** (Katok–Hasselblatt, Theorem 11.2.7):
every orientation-preserving circle homeomorphism `f : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ)`
whose rotation number has infinite additive order (irrational) is semiconjugate to the rigid
rotation `z ↦ z + rotationNumber f hf` by a continuous surjection
`h : C(AddCircle (1 : ℝ), AddCircle (1 : ℝ))`. -/
theorem exists_continuous_surjective_semiconj_rotation
    (f : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ)) (hf : IsOrientationPreserving f)
    (hord : addOrderOf (rotationNumber f hf) = 0) :
    ∃ h : C(AddCircle (1 : ℝ), AddCircle (1 : ℝ)),
      Function.Surjective h ∧ ∀ z : AddCircle (1 : ℝ), h (f z) = h z + rotationNumber f hf := by
  rcases hf with ⟨F, rfl⟩
  rw [rotationNumber_toCircleHomeomorph] at hord ⊢
  have hτ : Irrational (F : CircleDeg1Lift).translationNumber := by
    intro ⟨r, hr⟩
    have hfin : IsOfFinAddOrder (circleRotationNumber F) := by
      rw [circleRotationNumber, AddCircle.isOfFinAddOrder_iff_exists_rat_eq_div]
      exact ⟨r, by simpa [div_one] using hr⟩
    exact (addOrderOf_pos_iff.mpr hfin).ne' hord
  obtain ⟨H, hHcont, _, hHsemi, _⟩ := exists_continuous_semiconj_translation F hτ
  refine ⟨toCircleMap H hHcont, toCircleMap_surjective H hHcont, fun z => ?_⟩
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  rw [toCircleHomeomorph_coe, toCircleMap_coe, toCircleMap_coe, hHsemi x, AddCircle.coe_add]
  rfl

/-! ### Universal `ω`-limit set, unique minimal set, and Cantor/circle dichotomy -/

/-- The set of points on `AddCircle (1 : ℝ)` at which a monotone degree-`1` map `H` is not locally
constant. -/
def nonFlatSet (H : CircleDeg1Lift) : Set (AddCircle (1 : ℝ)) :=
  {z : AddCircle (1 : ℝ) | ∃ x : ℝ, (x : AddCircle (1 : ℝ)) = z ∧ ∀ ε > 0, H (x - ε) < H (x + ε)}

private lemma mem_nonFlatSet_iff (H : CircleDeg1Lift) (x : ℝ) :
    (x : AddCircle (1 : ℝ)) ∈ nonFlatSet H ↔ ∀ ε > 0, H (x - ε) < H (x + ε) := by
  constructor
  · rintro ⟨x', hx', hstrict⟩ ε hε
    obtain ⟨k, rfl⟩ := (addCircle_coe_eq_iff x' x).mp hx'
    have h1 := hstrict ε hε
    have hl : x' + k - ε = (x' - ε) + k := by ring
    have hr : x' + k + ε = (x' + ε) + k := by ring
    rw [hl, hr, H.map_add_int, H.map_add_int]
    linarith
  · intro h
    exact ⟨x, rfl, h⟩

private lemma isOpenMap_addCircle_coe : IsOpenMap ((↑) : ℝ → AddCircle (1 : ℝ)) :=
  (AddCircle.isLocalHomeomorph_coe (1 : ℝ)).isOpenMap

/-- **Exact characterization of `ω`-limit sets for irrational rotation number**: for any
`F : CircleDeg1Liftˣ` with `Irrational τ(F)` and any continuous monotone semiconjugacy `H` from `F`
to translation by `τ(F)`, EVERY point `z₀ : AddCircle (1 : ℝ)` has the exact same `ω`-limit set,
equal to `nonFlatSet H`. -/
theorem omegaLimit_eq_nonFlatSet (F : CircleDeg1Liftˣ)
    (hτ : Irrational (F : CircleDeg1Lift).translationNumber)
    {H : CircleDeg1Lift} (hH : ∀ x : ℝ, H (F x) = H x + (F : CircleDeg1Lift).translationNumber)
    (z₀ : AddCircle (1 : ℝ)) :
    ω⁺ (fun n u => (toCircleHomeomorph F)^[n] u) {z₀} = nonFlatSet H := by
  have hHcont : Continuous H := continuous_of_semiconj_irrational F hτ H hH
  let f := toCircleHomeomorph F
  let h : C(AddCircle (1 : ℝ), AddCircle (1 : ℝ)) := toCircleMap H hHcont
  have hsemi : ∀ z : AddCircle (1 : ℝ), h (f z) = h z + circleRotationNumber F := by
    intro z
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    change (H (F x) : AddCircle (1 : ℝ)) = (H x : AddCircle (1 : ℝ)) + circleRotationNumber F
    rw [hH x, AddCircle.coe_add]
    rfl
  have hsemi_iter : ∀ (n : ℕ) (z : AddCircle (1 : ℝ)),
      h (f^[n] z) = h z + n • circleRotationNumber F := by
    intro n
    induction n with
    | zero => intro z; simp
    | succ n ih =>
      intro z
      rw [Function.iterate_succ_apply', hsemi, ih, add_assoc, succ_nsmul]
  ext z
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  rw [mem_nonFlatSet_iff]
  constructor
  · -- If `H` is flat on `(x - ε, x + ε)`, its projection is an open neighborhood of `↑x`
    -- visited at most once by any forward orbit, contradicting `↑x ∈ ω⁺(z₀)`.
    intro hz
    by_contra hnot
    push Not at hnot
    obtain ⟨ε, hεpos, hflat⟩ := hnot
    have hconst : ∀ y ∈ Set.Ioo (x - ε) (x + ε), H y = H x := fun y hy => by
      have h1 : H (x - ε) ≤ H y := H.mono hy.1.le
      have h2 : H y ≤ H (x + ε) := H.mono hy.2.le
      have h3 : H (x - ε) ≤ H x := H.mono (by linarith)
      have h4 : H x ≤ H (x + ε) := H.mono (by linarith)
      linarith
    let U : Set (AddCircle (1 : ℝ)) := ((↑) : ℝ → AddCircle (1 : ℝ)) '' Set.Ioo (x - ε) (x + ε)
    have hUo : IsOpen U := isOpenMap_addCircle_coe _ isOpen_Ioo
    have hxU : (x : AddCircle (1 : ℝ)) ∈ U := ⟨x, ⟨by linarith, by linarith⟩, rfl⟩
    have hfreq := (mem_omegaLimit_iff_frequently (f := atTop) (ϕ := fun n u => f^[n] u)
      (s := {z₀}) (x : AddCircle (1 : ℝ))).mp hz U (hUo.mem_nhds hxU)
    rw [Filter.frequently_atTop] at hfreq
    obtain ⟨m, _, ⟨z₁, hz₁, hmU⟩⟩ := hfreq 0
    rw [Set.mem_singleton_iff] at hz₁; rw [hz₁] at hmU
    obtain ⟨n, hn_ge, ⟨z₂, hz₂, hnU⟩⟩ := hfreq (m + 1)
    rw [Set.mem_singleton_iff] at hz₂; rw [hz₂] at hnU
    obtain ⟨ym, hym_mem, hym_eq⟩ := hmU
    obtain ⟨yn, hyn_mem, hyn_eq⟩ := hnU
    dsimp only at hym_eq hyn_eq
    have hhm : h (f^[m] z₀) = h (x : AddCircle (1 : ℝ)) := by
      rw [← hym_eq, toCircleMap_coe, toCircleMap_coe, hconst ym hym_mem]
    have hhn : h (f^[n] z₀) = h (x : AddCircle (1 : ℝ)) := by
      rw [← hyn_eq, toCircleMap_coe, toCircleMap_coe, hconst yn hyn_mem]
    rw [hsemi_iter m z₀] at hhm
    rw [hsemi_iter n z₀] at hhn
    have hdiff_zero : (n - m) • circleRotationNumber F = 0 := by
      have h1 : m • circleRotationNumber F = n • circleRotationNumber F :=
        add_left_cancel (hhm.trans hhn.symm)
      have hn_eq : n = m + (n - m) := by omega
      have h2 : m • circleRotationNumber F + (n - m) • circleRotationNumber F =
          m • circleRotationNumber F + 0 := by
        rw [← add_nsmul, ← hn_eq, add_zero, h1]
      exact add_left_cancel h2
    have hpos_nm : 0 < n - m := by omega
    rw [circleRotationNumber, ← AddCircle.coe_nsmul, nsmul_eq_mul, AddCircle.coe_eq_zero_iff] at hdiff_zero
    obtain ⟨k, hk⟩ := hdiff_zero
    simp only [zsmul_eq_mul, mul_one] at hk
    apply hτ
    refine ⟨(k : ℚ) / (n - m : ℕ), ?_⟩
    have hneR : ((n - m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos_nm.ne'
    rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, div_eq_iff hneR, mul_comm]
    exact hk
  · -- Conversely, if `H (x - ε) < H (x + ε)` for every `ε > 0`, forward-orbit density of
    -- irrational rotation pulls back to show `↑x ∈ ω⁺(z₀)`.
    intro hstrict
    rw [mem_omegaLimit_iff_frequently]
    intro U hU
    rw [Filter.frequently_atTop]
    intro N
    have hcoe_cont : Continuous ((↑) : ℝ → AddCircle (1 : ℝ)) := AddCircle.continuous_mk' (1 : ℝ)
    have hpre : ((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' U ∈ 𝓝 x := hcoe_cont.continuousAt.preimage_mem_nhds hU
    rw [Metric.mem_nhds_iff] at hpre
    obtain ⟨ε₁, hε₁pos, hε₁⟩ := hpre
    set ε : ℝ := ε₁ / 2
    have hεpos : 0 < ε := half_pos hε₁pos
    have hH_lt : H (x - ε) < H (x + ε) := hstrict ε hεpos
    -- The open interval `(H (x - ε), H (x + ε))` has length `< 1` and projects to a nonempty open set.
    let V : Set (AddCircle (1 : ℝ)) :=
      ((↑) : ℝ → AddCircle (1 : ℝ)) '' Set.Ioo (H (x - ε)) (H (x + ε))
    have hVo : IsOpen V := isOpenMap_addCircle_coe _ isOpen_Ioo
    have hVne : V.Nonempty := ⟨(((H (x - ε) + H (x + ε)) / 2 : ℝ) : AddCircle (1 : ℝ)),
      ⟨(H (x - ε) + H (x + ε)) / 2, ⟨by linarith, by linarith⟩, rfl⟩⟩
    obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk_surjective z₀
    have hdense := dense_tail_nat_nsmul_add_of_irrational hτ (h (x₀ : AddCircle (1 : ℝ))) N
    obtain ⟨v, hvV, ⟨n, hn_ge, hv_eq⟩⟩ := hdense.inter_open_nonempty V hVo hVne
    obtain ⟨y, hy_mem, hy_coe⟩ := hvV
    have hcoe_eq : (((H ((F ^ n : CircleDeg1Liftˣ) x₀) : ℝ)) : AddCircle (1 : ℝ)) =
        (y : AddCircle (1 : ℝ)) := by
      rw [hy_coe, hv_eq]
      change ((H ((F ^ n : CircleDeg1Liftˣ) x₀) : ℝ) : AddCircle (1 : ℝ)) =
        h (x₀ : AddCircle (1 : ℝ)) + n • circleRotationNumber F
      rw [← hsemi_iter n (x₀ : AddCircle (1 : ℝ))]
      change toCircleMap H hHcont (((F ^ n : CircleDeg1Liftˣ) x₀ : ℝ) : AddCircle (1 : ℝ)) =
        toCircleMap H hHcont (f^[n] (x₀ : AddCircle (1 : ℝ)))
      rw [toCircleHomeomorph_pow_coe]
    obtain ⟨k, hk⟩ := (addCircle_coe_eq_iff (H ((F ^ n : CircleDeg1Liftˣ) x₀)) y).mp hcoe_eq
    have hH_shift : H (((F ^ n : CircleDeg1Liftˣ) : CircleDeg1Lift) x₀ + k) = y := by
      rw [H.map_add_int]
      linarith
    have hx_lo : x - ε < ((F ^ n : CircleDeg1Liftˣ) : CircleDeg1Lift) x₀ + k := by
      by_contra hle
      have h1 := H.mono (not_lt.mp hle)
      rw [hH_shift] at h1
      linarith [hy_mem.1]
    have hx_hi : ((F ^ n : CircleDeg1Liftˣ) : CircleDeg1Lift) x₀ + k < x + ε := by
      by_contra hle
      have h1 := H.mono (not_lt.mp hle)
      rw [hH_shift] at h1
      linarith [hy_mem.2]
    have hball : ((F ^ n : CircleDeg1Liftˣ) : CircleDeg1Lift) x₀ + k ∈ Metric.ball x ε₁ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have hε_lt : ε < ε₁ := half_lt_self hε₁pos
      exact ⟨by linarith, by linarith⟩
    have hmemU : ((((F ^ n : CircleDeg1Liftˣ) : CircleDeg1Lift) x₀ + k : ℝ) : AddCircle (1 : ℝ)) ∈ U :=
      hε₁ hball
    have hfn_eq : f^[n] (x₀ : AddCircle (1 : ℝ)) =
        ((((F ^ n : CircleDeg1Liftˣ) : CircleDeg1Lift) x₀ + k : ℝ) : AddCircle (1 : ℝ)) := by
      rw [AddCircle.coe_add]
      have hk0 : ((k : ℝ) : AddCircle (1 : ℝ)) = 0 := by
        rw [AddCircle.coe_eq_zero_iff]; exact ⟨k, by simp⟩
      rw [hk0, add_zero, toCircleHomeomorph_pow_coe]
    refine ⟨n, hn_ge, ⟨(x₀ : AddCircle (1 : ℝ)), Set.mem_singleton _, ?_⟩⟩
    change f^[n] (x₀ : AddCircle (1 : ℝ)) ∈ U
    rw [hfn_eq]
    exact hmemU

/-- **Universal `ω`-limit set**: when an orientation-preserving circle homeomorphism `f` has
irrational rotation number, all points `z₁, z₂ : AddCircle (1 : ℝ)` share the exact same
`ω`-limit set. -/
theorem omegaLimit_eq_omegaLimit_of_irrational
    (f : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ)) (hf : IsOrientationPreserving f)
    (hord : addOrderOf (rotationNumber f hf) = 0) (z₁ z₂ : AddCircle (1 : ℝ)) :
    ω⁺ (fun n u => f^[n] u) {z₁} = ω⁺ (fun n u => f^[n] u) {z₂} := by
  rcases hf with ⟨F, rfl⟩
  rw [rotationNumber_toCircleHomeomorph] at hord
  have hτ : Irrational (F : CircleDeg1Lift).translationNumber := by
    intro ⟨r, hr⟩
    have hfin : IsOfFinAddOrder (circleRotationNumber F) := by
      rw [circleRotationNumber, AddCircle.isOfFinAddOrder_iff_exists_rat_eq_div]
      exact ⟨r, by simpa [div_one] using hr⟩
    exact (addOrderOf_pos_iff.mpr hfin).ne' hord
  obtain ⟨H, _, _, hHsemi, _⟩ := exists_continuous_semiconj_translation F hτ
  rw [omegaLimit_eq_nonFlatSet F hτ hHsemi z₁, omegaLimit_eq_nonFlatSet F hτ hHsemi z₂]

/-- The common `ω`-limit set `Ω(f) := ω⁺(f, {0})` of an orientation-preserving circle homeomorphism
with irrational rotation number (proved below to be the unique minimal nonempty closed
`f`-invariant set). -/
def minimalSet (f : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ)) : Set (AddCircle (1 : ℝ)) :=
  ω⁺ (fun n u => f^[n] u) {0}

theorem minimalSet_eq_omegaLimit
    (f : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ)) (hf : IsOrientationPreserving f)
    (hord : addOrderOf (rotationNumber f hf) = 0) (z : AddCircle (1 : ℝ)) :
    minimalSet f = ω⁺ (fun n u => f^[n] u) {z} :=
  omegaLimit_eq_omegaLimit_of_irrational f hf hord 0 z

theorem minimalSet_nonempty (f : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ)) :
    (minimalSet f).Nonempty :=
  nonempty_omegaLimit atTop (fun n u => f^[n] u) {0} (Set.singleton_nonempty 0)

theorem minimalSet_isClosed (f : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ)) :
    IsClosed (minimalSet f) :=
  isClosed_omegaLimit atTop (fun n u => f^[n] u) {0}

/-- `minimalSet f` is `f`-invariant (`f '' minimalSet f = minimalSet f`). -/
theorem minimalSet_invariant (f : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ))
    (hf : IsOrientationPreserving f) (hord : addOrderOf (rotationNumber f hf) = 0) :
    f '' minimalSet f = minimalSet f := by
  have hmaps : MapsTo f (minimalSet f) (minimalSet f) := by
    have h1 : MapsTo f (ω⁺ (fun n u => f^[n] u) {0}) (ω⁺ (fun n u => f^[n] u) {f 0}) :=
      mapsTo_omegaLimit (s := {0}) (s' := {f 0}) (ga := f) (gb := f)
        (by simp [MapsTo])
        (fun n x => by rw [← Function.iterate_succ_apply' f n x, Function.iterate_succ_apply f n x])
        f.continuous
    rw [← minimalSet_eq_omegaLimit f hf hord (f 0)] at h1
    exact h1
  have hmaps_symm : MapsTo f.symm (minimalSet f) (minimalSet f) := by
    have h1 : MapsTo f.symm (ω⁺ (fun n u => f^[n] u) {0}) (ω⁺ (fun n u => f^[n] u) {f.symm 0}) :=
      mapsTo_omegaLimit (s := {0}) (s' := {f.symm 0}) (ga := f.symm) (gb := f.symm)
        (by simp [MapsTo])
        (fun n x => by
          induction n with
          | zero => simp
          | succ n ih =>
            rw [Function.iterate_succ_apply' f n x, Homeomorph.symm_apply_apply,
              Function.iterate_succ_apply' f n (f.symm x), ← ih, Homeomorph.apply_symm_apply])
        f.symm.continuous
    rw [← minimalSet_eq_omegaLimit f hf hord (f.symm 0)] at h1
    exact h1
  refine Set.Subset.antisymm (hmaps.image_subset) ?_
  intro y hy
  exact ⟨f.symm y, hmaps_symm hy, f.apply_symm_apply y⟩

/-- **Unique minimal closed invariant set**: every nonempty closed forward-invariant subset `K` of
`AddCircle (1 : ℝ)` contains `minimalSet f`. -/
theorem minimalSet_subset_of_isClosed_invariant
    (f : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ)) (hf : IsOrientationPreserving f)
    (hord : addOrderOf (rotationNumber f hf) = 0)
    {K : Set (AddCircle (1 : ℝ))} (hne : K.Nonempty) (hclosed : IsClosed K)
    (hinv : f '' K ⊆ K) :
    minimalSet f ⊆ K := by
  obtain ⟨z₀, hz₀⟩ := hne
  rw [minimalSet_eq_omegaLimit f hf hord z₀]
  have horb_sub : ∀ n : ℕ, f^[n] z₀ ∈ K := by
    intro n
    induction n with
    | zero => exact hz₀
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hinv ⟨f^[n] z₀, ih, rfl⟩
  have himg_sub : Set.image2 (fun n u => f^[n] u) Set.univ {z₀} ⊆ K := by
    rintro _ ⟨n, _, z', hz', rfl⟩
    rw [Set.mem_singleton_iff] at hz'
    subst hz'
    exact horb_sub n
  calc
    ω⁺ (fun n u => f^[n] u) {z₀}
        ⊆ closure (Set.image2 (fun n u => f^[n] u) Set.univ {z₀}) :=
      omegaLimit_subset_closure_image2 atTop (fun n u => f^[n] u) {z₀} Filter.univ_mem
    _ ⊆ closure K := closure_mono himg_sub
    _ = K := hclosed.closure_eq

/-- Every point of `minimalSet f` has orbit dense in `minimalSet f`. -/
theorem closure_range_iterate_eq_minimalSet
    (f : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ)) (hf : IsOrientationPreserving f)
    (hord : addOrderOf (rotationNumber f hf) = 0)
    {z : AddCircle (1 : ℝ)} (hz : z ∈ minimalSet f) :
    closure (Set.range fun n : ℕ => f^[n] z) = minimalSet f := by
  have hsub : Set.range (fun n : ℕ => f^[n] z) ⊆ minimalSet f := by
    rintro _ ⟨n, rfl⟩
    induction n with
    | zero => exact hz
    | succ n ih =>
      dsimp only at ih ⊢
      rw [Function.iterate_succ_apply', ← minimalSet_invariant f hf hord]
      exact ⟨f^[n] z, ih, rfl⟩
  refine Set.Subset.antisymm ((minimalSet_isClosed f).closure_subset_iff.mpr hsub) ?_
  rw [minimalSet_eq_omegaLimit f hf hord z]
  have himg : Set.image2 (fun n u => f^[n] u) Set.univ {z} = Set.range (fun n : ℕ => f^[n] z) := by
    ext u
    simp
  rw [← himg]
  exact omegaLimit_subset_closure_image2 atTop (fun n u => f^[n] u) {z} Filter.univ_mem

/-- **`minimalSet f` is perfect** (closed and has no isolated points). -/
theorem minimalSet_perfect (f : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ))
    (hf : IsOrientationPreserving f) (hord : addOrderOf (rotationNumber f hf) = 0) :
    Perfect (minimalSet f) := by
  refine ⟨minimalSet_isClosed f, ?_⟩
  rw [preperfect_iff_nhds]
  intro z hz U hU
  have hno_per : ∀ n : ℕ, 0 < n → f^[n] z ≠ z := by
    intro n hn heq
    have hfin : IsOfFinAddOrder (rotationNumber f hf) :=
      (exists_mem_periodicPts_iff_isOfFinAddOrder_rotationNumber f hf).mp ⟨z, n, hn, heq⟩
    exact (addOrderOf_pos_iff.mpr hfin).ne' hord
  have hz_mem : z ∈ ω⁺ (fun n u => f^[n] u) {z} := by
    rw [← minimalSet_eq_omegaLimit f hf hord z]
    exact hz
  have hfreq := (mem_omegaLimit_iff_frequently (f := atTop) (ϕ := fun n u => f^[n] u)
    (s := {z}) z).mp hz_mem U hU
  rw [Filter.frequently_atTop] at hfreq
  obtain ⟨n, hn_ge, ⟨z', hz', hfz'⟩⟩ := hfreq 1
  rw [Set.mem_singleton_iff] at hz'
  rw [hz'] at hfz'
  have hmem_min : f^[n] z ∈ minimalSet f := by
    induction n with
    | zero => omega
    | succ m _ =>
      have : ∀ k : ℕ, f^[k] z ∈ minimalSet f := by
        intro k
        induction k with
        | zero => exact hz
        | succ k ihk =>
          rw [Function.iterate_succ_apply', ← minimalSet_invariant f hf hord]
          exact ⟨f^[k] z, ihk, rfl⟩
      exact this (m + 1)
  exact ⟨f^[n] z, ⟨hfz', hmem_min⟩, hno_per n hn_ge⟩

private lemma isTotallyDisconnected_of_empty_interior_addCircle
    {K : Set (AddCircle (1 : ℝ))} (hint : interior K = ∅) :
    IsTotallyDisconnected K := by
  intro C hCK hCconn z₁ hz₁ z₂ hz₂
  by_contra hne
  obtain ⟨x₁, rfl⟩ := QuotientAddGroup.mk_surjective z₁
  obtain ⟨x₂, rfl⟩ := QuotientAddGroup.mk_surjective z₂
  -- Adjust `x₂` by an integer so that `x₁ < x₂ < x₁ + 1`.
  set t : ℝ := x₁ + Int.fract (x₂ - x₁)
  have ht_coe : (t : AddCircle (1 : ℝ)) = (x₂ : AddCircle (1 : ℝ)) := by
    have heq : t = x₂ + ((-⌊x₂ - x₁⌋ : ℤ) : ℝ) := by
      dsimp [t]; rw [Int.fract]; push_cast; ring
    rw [heq, AddCircle.coe_add]
    have h0 : (((-⌊x₂ - x₁⌋ : ℤ) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [AddCircle.coe_eq_zero_iff]; exact ⟨-⌊x₂ - x₁⌋, by simp⟩
    rw [h0, add_zero]
  have hx₁_lt_t : x₁ < t := by
    have hfrac_ne : Int.fract (x₂ - x₁) ≠ 0 := by
      intro h0
      apply hne
      rw [← ht_coe]
      have ht_eq : t = x₁ := by dsimp [t]; rw [h0, add_zero]
      rw [ht_eq]
    have hfrac_pos : 0 < Int.fract (x₂ - x₁) :=
      lt_of_le_of_ne (Int.fract_nonneg _) hfrac_ne.symm
    dsimp [t]; linarith
  have ht_lt : t < x₁ + 1 := by
    dsimp [t]; linarith [Int.fract_lt_one (x₂ - x₁)]
  let A₁ : Set (AddCircle (1 : ℝ)) := ((↑) : ℝ → AddCircle (1 : ℝ)) '' Set.Ioo x₁ t
  let A₂ : Set (AddCircle (1 : ℝ)) := ((↑) : ℝ → AddCircle (1 : ℝ)) '' Set.Ioo t (x₁ + 1)
  have hA₁o : IsOpen A₁ := isOpenMap_addCircle_coe _ isOpen_Ioo
  have hA₂o : IsOpen A₂ := isOpenMap_addCircle_coe _ isOpen_Ioo
  -- Neither open arc `A₁`, `A₂` can be contained in `C ⊆ K`, because `interior K = ∅`.
  have hnotA₁ : ¬ A₁ ⊆ C := by
    intro hsub
    have hsub_int : A₁ ⊆ interior K := interior_maximal (hsub.trans hCK) hA₁o
    rw [hint] at hsub_int
    have hmem : (((x₁ + t) / 2 : ℝ) : AddCircle (1 : ℝ)) ∈ A₁ :=
      ⟨(x₁ + t) / 2, ⟨by linarith, by linarith⟩, rfl⟩
    exact hsub_int hmem
  have hnotA₂ : ¬ A₂ ⊆ C := by
    intro hsub
    have hsub_int : A₂ ⊆ interior K := interior_maximal (hsub.trans hCK) hA₂o
    rw [hint] at hsub_int
    have hmem : (((t + (x₁ + 1)) / 2 : ℝ) : AddCircle (1 : ℝ)) ∈ A₂ :=
      ⟨(t + (x₁ + 1)) / 2, ⟨by linarith, by linarith⟩, rfl⟩
    exact hsub_int hmem
  rw [Set.not_subset] at hnotA₁ hnotA₂
  obtain ⟨p₁, ⟨a₁, ha₁_mem, rfl⟩, hp₁_not⟩ := hnotA₁
  obtain ⟨p₂, ⟨a₂, ha₂_mem, rfl⟩, hp₂_not⟩ := hnotA₂
  -- Now `x₁ < a₁ < t < a₂ < x₁ + 1`, so the two open arcs `(a₁, a₂)` and `(a₂, a₁ + 1)` separate
  -- `↑t` and `↑x₁` inside `AddCircle (1 : ℝ) \ {↑a₁, ↑a₂} ⊇ C`, contradicting `IsPreconnected C`.
  let U : Set (AddCircle (1 : ℝ)) := ((↑) : ℝ → AddCircle (1 : ℝ)) '' Set.Ioo a₁ a₂
  let V : Set (AddCircle (1 : ℝ)) := ((↑) : ℝ → AddCircle (1 : ℝ)) '' Set.Ioo a₂ (a₁ + 1)
  have hUo : IsOpen U := isOpenMap_addCircle_coe _ isOpen_Ioo
  have hVo : IsOpen V := isOpenMap_addCircle_coe _ isOpen_Ioo
  have hdisj : Disjoint U V := by
    rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, hvu⟩
    obtain ⟨k, hk⟩ := (addCircle_coe_eq_iff v u).mp hvu
    have h1 : (k : ℝ) = u - v := by linarith
    have hlo : (-1 : ℝ) < (k : ℝ) := by linarith [hu.1, hv.2]
    have hhi : (k : ℝ) < 0 := by linarith [hu.2, hv.1]
    have hloZ : (-1 : ℤ) < k := by exact_mod_cast hlo
    have hhiZ : k < 0 := by exact_mod_cast hhi
    omega
  have hcover : C ⊆ U ∪ V := by
    intro w hwC
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective w
    set s : ℝ := a₁ + Int.fract (y - a₁)
    have hs_coe : (s : AddCircle (1 : ℝ)) = (y : AddCircle (1 : ℝ)) := by
      have heq : s = y + ((-⌊y - a₁⌋ : ℤ) : ℝ) := by
        dsimp [s]; rw [Int.fract]; push_cast; ring
      rw [heq, AddCircle.coe_add]
      have h0 : (((-⌊y - a₁⌋ : ℤ) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
        rw [AddCircle.coe_eq_zero_iff]; exact ⟨-⌊y - a₁⌋, by simp⟩
      rw [h0, add_zero]
    have hs_ge : a₁ ≤ s := by dsimp [s]; linarith [Int.fract_nonneg (y - a₁)]
    have hs_lt : s < a₁ + 1 := by dsimp [s]; linarith [Int.fract_lt_one (y - a₁)]
    have hs_ne1 : s ≠ a₁ := by
      intro h; apply hp₁_not; rw [← h, hs_coe]; exact hwC
    have hs_ne2 : s ≠ a₂ := by
      intro h; apply hp₂_not; rw [← h, hs_coe]; exact hwC
    rcases lt_or_gt_of_ne hs_ne2 with hlt | hgt
    · left; exact ⟨s, ⟨lt_of_le_of_ne hs_ge hs_ne1.symm, hlt⟩, hs_coe⟩
    · right; exact ⟨s, ⟨hgt, hs_lt⟩, hs_coe⟩
  have hCU : (C ∩ U).Nonempty := ⟨(x₂ : AddCircle (1 : ℝ)), hz₂,
    ⟨t, ⟨ha₁_mem.2, ha₂_mem.1⟩, ht_coe⟩⟩
  have hCV : (C ∩ V).Nonempty := ⟨(x₁ : AddCircle (1 : ℝ)), hz₁,
    ⟨x₁ + 1, ⟨ha₂_mem.2, by linarith [ha₁_mem.1]⟩, by simp⟩⟩
  obtain ⟨w, hwC, hwU, hwV⟩ := hCconn U V hUo hVo hcover hCU hCV
  exact Set.disjoint_left.mp hdisj hwU hwV

/-- **Poincaré Dichotomy** (Katok–Hasselblatt, Theorem 11.2.7): for an orientation-preserving
circle homeomorphism `f` with irrational rotation number, its unique minimal set `minimalSet f`
is either the entire circle `Set.univ` or a compact, perfect, nowhere-dense, totally disconnected
(Cantor) subset of `AddCircle (1 : ℝ)`. -/
theorem minimalSet_eq_univ_or_cantor
    (f : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ)) (hf : IsOrientationPreserving f)
    (hord : addOrderOf (rotationNumber f hf) = 0) :
    minimalSet f = Set.univ ∨
      (IsNowhereDense (minimalSet f) ∧ IsTotallyDisconnected (minimalSet f) ∧
        Perfect (minimalSet f)) := by
  by_cases hint : (interior (minimalSet f)).Nonempty
  · left
    -- The full `ℤ`-orbit of `interior (minimalSet f)` is a nonempty open `f`-invariant subset of
    -- `minimalSet f`; its complement is closed and `f`-invariant, hence empty by minimality.
    let V : Set (AddCircle (1 : ℝ)) :=
      (⋃ n : ℕ, (f^[n]) '' interior (minimalSet f)) ∪
        (⋃ n : ℕ, (f.symm^[n]) '' interior (minimalSet f))
    have hisOpen_iter : ∀ (g : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ)) (n : ℕ) {s : Set (AddCircle (1 : ℝ))},
        IsOpen s → IsOpen (g^[n] '' s) := by
      intro g n s hs
      induction n with
      | zero => simpa using hs
      | succ n ih =>
        rw [Function.iterate_succ', Set.image_comp]
        exact g.isOpenMap _ ih
    have hVo : IsOpen V := by
      refine IsOpen.union (isOpen_iUnion fun n => hisOpen_iter f n isOpen_interior)
        (isOpen_iUnion fun n => hisOpen_iter f.symm n isOpen_interior)
    have hV_sub : V ⊆ minimalSet f := by
      have hfinv_nat : ∀ n : ℕ, f^[n] '' minimalSet f = minimalSet f := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Function.iterate_succ', Set.image_comp, ih, minimalSet_invariant f hf hord]
      have hfsymm_inv : f.symm '' minimalSet f = minimalSet f := by
        have h1 := minimalSet_invariant f hf hord
        calc
          f.symm '' minimalSet f = f.symm '' (f '' minimalSet f) := by rw [h1]
          _ = (f.symm ∘ f) '' minimalSet f := (Set.image_comp _ _ _).symm
          _ = minimalSet f := by
            have : f.symm ∘ f = id := funext f.symm_apply_apply
            rw [this, Set.image_id]
      have hfsymm_nat : ∀ n : ℕ, f.symm^[n] '' minimalSet f = minimalSet f := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Function.iterate_succ', Set.image_comp, ih, hfsymm_inv]
      refine Set.union_subset (Set.iUnion_subset fun n => ?_) (Set.iUnion_subset fun n => ?_)
      · exact (Set.image_mono interior_subset).trans (hfinv_nat n).subset
      · exact (Set.image_mono interior_subset).trans (hfsymm_nat n).subset
    have hV_ne : V.Nonempty := by
      obtain ⟨z, hz⟩ := hint
      exact ⟨z, Or.inl (Set.mem_iUnion.mpr ⟨0, ⟨z, hz, rfl⟩⟩)⟩
    have hV_inv : f '' V = V := by
      refine Set.Subset.antisymm ?_ ?_
      · rintro _ ⟨y, hy, rfl⟩
        rcases hy with hy1 | hy2
        · obtain ⟨n, ⟨u, hu, rfl⟩⟩ := Set.mem_iUnion.mp hy1
          left
          refine Set.mem_iUnion.mpr ⟨n + 1, ⟨u, hu, ?_⟩⟩
          rw [Function.iterate_succ_apply']
        · obtain ⟨n, ⟨u, hu, rfl⟩⟩ := Set.mem_iUnion.mp hy2
          cases n with
          | zero =>
            left
            exact Set.mem_iUnion.mpr ⟨1, ⟨u, hu, rfl⟩⟩
          | succ m =>
            right
            refine Set.mem_iUnion.mpr ⟨m, ⟨u, hu, ?_⟩⟩
            rw [Function.iterate_succ_apply', Homeomorph.apply_symm_apply]
      · intro y hy
        refine ⟨f.symm y, ?_, f.apply_symm_apply y⟩
        rcases hy with hy1 | hy2
        · obtain ⟨n, ⟨u, hu, rfl⟩⟩ := Set.mem_iUnion.mp hy1
          cases n with
          | zero =>
            right
            exact Set.mem_iUnion.mpr ⟨1, ⟨u, hu, rfl⟩⟩
          | succ m =>
            left
            refine Set.mem_iUnion.mpr ⟨m, ⟨u, hu, ?_⟩⟩
            rw [Function.iterate_succ_apply', Homeomorph.symm_apply_apply]
        · obtain ⟨n, ⟨u, hu, rfl⟩⟩ := Set.mem_iUnion.mp hy2
          right
          refine Set.mem_iUnion.mpr ⟨n + 1, ⟨u, hu, ?_⟩⟩
          rw [Function.iterate_succ_apply']
    have hVc_inv : f '' Vᶜ ⊆ Vᶜ := by
      rintro _ ⟨y, hy, rfl⟩ hmem
      rw [← hV_inv] at hmem
      obtain ⟨y', hy', hyy'⟩ := hmem
      exact hy (f.injective hyy' ▸ hy')
    have hVc_empty : Vᶜ = ∅ := by
      by_contra hne
      have hne' : Vᶜ.Nonempty := Set.nonempty_iff_ne_empty.mpr hne
      have hmin_sub : minimalSet f ⊆ Vᶜ :=
        minimalSet_subset_of_isClosed_invariant f hf hord hne' hVo.isClosed_compl hVc_inv
      obtain ⟨z, hzV⟩ := hV_ne
      exact hmin_sub (hV_sub hzV) hzV
    have hV_univ : V = Set.univ := Set.compl_empty_iff.mp hVc_empty
    exact Set.eq_univ_of_univ_subset (hV_univ ▸ hV_sub)
  · right
    have hint_eq : interior (minimalSet f) = ∅ := Set.not_nonempty_iff_eq_empty.mp hint
    have hnd : IsNowhereDense (minimalSet f) := by
      rw [IsNowhereDense, (minimalSet_isClosed f).closure_eq]
      exact hint_eq
    exact ⟨hnd, isTotallyDisconnected_of_empty_interior_addCircle hint_eq,
      minimalSet_perfect f hf hord⟩

/-! ### Poincaré's Topological Conjugacy Theorem (Katok–Hasselblatt Cor. 11.2.8) -/

/-- **Poincaré's Topological Conjugacy Theorem** (Katok–Hasselblatt, Corollary 11.2.8): for a unit
lift `F : CircleDeg1Liftˣ` with irrational translation number `τ(F)`, `f := toCircleHomeomorph F`,
and any monotone degree-`1` semiconjugacy `H : CircleDeg1Lift` (`H (F x) = H x + τ(F)`), the
following five conditions are equivalent:
1. `f` has a dense forward orbit;
2. every forward orbit of `f` is dense (minimality);
3. `minimalSet f = Set.univ`;
4. `H` is strictly monotone (`StrictMono H`);
5. `f` is topologically conjugate to the rigid irrational rotation `z ↦ z + circleRotationNumber F`
   by an orientation-preserving homeomorphism `h : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ)`. -/
theorem tfae_minimal_conj_irrational_rotation (F : CircleDeg1Liftˣ)
    (hτ : Irrational (F : CircleDeg1Lift).translationNumber)
    {H : CircleDeg1Lift} (hH : ∀ x : ℝ, H (F x) = H x + (F : CircleDeg1Lift).translationNumber) :
    List.TFAE [
      ∃ z : AddCircle (1 : ℝ), Dense (Set.range fun n : ℕ => (toCircleHomeomorph F)^[n] z),
      ∀ z : AddCircle (1 : ℝ), Dense (Set.range fun n : ℕ => (toCircleHomeomorph F)^[n] z),
      minimalSet (toCircleHomeomorph F) = Set.univ,
      StrictMono H,
      ∃ h : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ),
        IsOrientationPreserving h ∧
        ∀ z : AddCircle (1 : ℝ), h (toCircleHomeomorph F z) = h z + circleRotationNumber F
    ] := by
  let f := toCircleHomeomorph F
  have hf : IsOrientationPreserving f := isOrientationPreserving_toCircleHomeomorph F
  have hord : addOrderOf (rotationNumber f hf) = 0 := by
    rw [rotationNumber_toCircleHomeomorph]
    by_contra hne
    have hfin : IsOfFinAddOrder (circleRotationNumber F) :=
      addOrderOf_pos_iff.mp (Nat.pos_of_ne_zero hne)
    rw [circleRotationNumber, AddCircle.isOfFinAddOrder_iff_exists_rat_eq_div] at hfin
    obtain ⟨r, hr⟩ := hfin
    exact hτ ⟨r, by simpa [div_one] using hr⟩
  -- Prove the cycle `(1) → (3) → (4) → (5) → (2) → (1)`.
  tfae_have 1 → 3 := by
    rintro ⟨z₀, hdense⟩
    rw [minimalSet_eq_omegaLimit f hf hord z₀]
    refine Set.eq_univ_of_forall fun z => ?_
    rw [mem_omegaLimit_iff_frequently]
    intro U hU
    rw [Filter.frequently_atTop]
    intro N
    -- Removing finitely many points `{f^[k] z₀ | k < N}` from a neighborhood of `z` in `AddCircle 1`
    -- still leaves a nonempty open set, so the dense orbit enters `U` at some `n ≥ N`.
    let S : Set (AddCircle (1 : ℝ)) := (fun k : Fin N => f^[k.val] z₀) '' Set.univ
    have hSfin : S.Finite := Set.finite_univ.image _
    have hSclosed : IsClosed S := hSfin.isClosed
    have hVopen : IsOpen (interior U \ S) := isOpen_interior.sdiff hSclosed
    have hVne : (interior U \ S).Nonempty := by
      -- Since `z ∈ interior U`, `interior U` contains an open arc `↑ '' (x - ε, x + ε)`, which is
      -- infinite, so it cannot be contained in the finite set `S`.
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
      have hcoe_cont : Continuous ((↑) : ℝ → AddCircle (1 : ℝ)) := AddCircle.continuous_mk' (1 : ℝ)
      have hpre := hcoe_cont.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hU))
      rw [Metric.mem_nhds_iff] at hpre
      obtain ⟨ε, hεpos, hε⟩ := hpre
      set δ : ℝ := min ε (1 / 2)
      have hδpos : 0 < δ := lt_min hεpos (by norm_num)
      have hinj : Set.InjOn ((↑) : ℝ → AddCircle (1 : ℝ)) (Set.Ioo x (x + δ)) := by
        intro a ha b hb hab
        obtain ⟨k, hk⟩ := (addCircle_coe_eq_iff a b).mp hab
        have hlo : (-1 : ℝ) < (k : ℝ) := by
          have : δ ≤ 1 / 2 := min_le_right _ _
          linarith [ha.1, ha.2, hb.1, hb.2]
        have hhi : (k : ℝ) < 1 := by
          have : δ ≤ 1 / 2 := min_le_right _ _
          linarith [ha.1, ha.2, hb.1, hb.2]
        have hloZ : (-1 : ℤ) < k := by exact_mod_cast hlo
        have hhiZ : k < 1 := by exact_mod_cast hhi
        have hk0 : k = 0 := by omega
        subst hk0
        simp only [Int.cast_zero, add_zero] at hk
        exact hk.symm
      have hinf : (((↑) : ℝ → AddCircle (1 : ℝ)) '' Set.Ioo x (x + δ)).Infinite :=
        (Set.Ioo_infinite (by linarith)).image hinj
      have hsub_int : ((↑) : ℝ → AddCircle (1 : ℝ)) '' Set.Ioo x (x + δ) ⊆ interior U := by
        rintro _ ⟨y, hy, rfl⟩
        apply hε
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have hδle : δ ≤ ε := min_le_left _ _
        exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hdiff_inf : (interior U \ S).Infinite := (hinf.mono hsub_int).sdiff hSfin
      exact hdiff_inf.nonempty
    obtain ⟨u, huV, ⟨n, rfl⟩⟩ := hdense.inter_open_nonempty (interior U \ S) hVopen hVne
    have hn_ge : N ≤ n := by
      by_contra hlt
      exact huV.2 ⟨⟨n, not_le.mp hlt⟩, Set.mem_univ _, rfl⟩
    refine ⟨n, hn_ge, ⟨z₀, Set.mem_singleton z₀, ?_⟩⟩
    change f^[n] z₀ ∈ U
    exact interior_subset huV.1
  tfae_have 3 → 4 := by
    intro huniv a b hab
    have hmid : (((a + b) / 2 : ℝ) : AddCircle (1 : ℝ)) ∈ nonFlatSet H := by
      rw [← omegaLimit_eq_nonFlatSet F hτ hH 0]
      change (((a + b) / 2 : ℝ) : AddCircle (1 : ℝ)) ∈ minimalSet f
      rw [huniv]
      trivial
    have hstrict := (mem_nonFlatSet_iff H ((a + b) / 2)).mp hmid ((b - a) / 2) (by linarith)
    have h1 : (a + b) / 2 - (b - a) / 2 = a := by ring
    have h2 : (a + b) / 2 + (b - a) / 2 = b := by ring
    rw [h1, h2] at hstrict
    exact hstrict
  tfae_have 4 → 5 := by
    intro hstrict
    have hbij : Function.Bijective H :=
      ⟨hstrict.injective, surjective_of_semiconj_irrational F hτ H hH⟩
    let Hu : CircleDeg1Liftˣ := (CircleDeg1Lift.isUnit_iff_bijective.mpr hbij).unit
    have hHu_coe : ∀ x : ℝ, (Hu : CircleDeg1Lift) x = H x := fun _ => rfl
    refine ⟨toCircleHomeomorph Hu, isOrientationPreserving_toCircleHomeomorph Hu, fun z => ?_⟩
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    rw [toCircleHomeomorph_coe, toCircleHomeomorph_coe, toCircleHomeomorph_coe,
      hHu_coe, hHu_coe, hH x, AddCircle.coe_add]
    rfl
  tfae_have 5 → 2 := by
    rintro ⟨h, _, hconj⟩ z
    have hiter : ∀ n : ℕ, h (f^[n] z) = h z + n • circleRotationNumber F := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply', hconj, ih, add_assoc, succ_nsmul]
    have hdense_rot : Dense (Set.range fun n : ℕ => h z + n • circleRotationNumber F) := by
      have htail := dense_tail_nat_nsmul_add_of_irrational hτ (h z) 0
      refine htail.mono ?_
      rintro _ ⟨n, _, rfl⟩
      exact ⟨n, rfl⟩
    have hrange : Set.range (fun n : ℕ => f^[n] z) =
        h.symm '' Set.range (fun n : ℕ => h z + n • circleRotationNumber F) := by
      ext u
      constructor
      · rintro ⟨n, rfl⟩
        exact ⟨h (f^[n] z), ⟨n, (hiter n).symm⟩, h.symm_apply_apply _⟩
      · rintro ⟨v, ⟨n, rfl⟩, rfl⟩
        refine ⟨n, ?_⟩
        dsimp only
        rw [← hiter n, h.symm_apply_apply]
    rw [hrange, Dense]
    intro u
    have hu : h u ∈ closure (Set.range fun n : ℕ => h z + n • circleRotationNumber F) := hdense_rot (h u)
    have hmem : h.symm (h u) ∈ closure (h.symm '' Set.range fun n : ℕ => h z + n • circleRotationNumber F) :=
      image_closure_subset_closure_image h.symm.continuous ⟨h u, hu, rfl⟩
    simpa [h.symm_apply_apply] using hmem
  tfae_have 2 → 1 := fun hall => ⟨0, hall 0⟩
  tfae_finish

/-- **Poincaré's Topological Conjugacy Theorem** (direct circle statement): if an
orientation-preserving homeomorphism `f : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ)` has irrational
rotation number and admits a dense forward orbit, then `f` is topologically conjugate to the rigid
rotation `z ↦ z + rotationNumber f hf` via an orientation-preserving circle homeomorphism
`h : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ)`. -/
theorem exists_orientationPreserving_conj_rotation_of_dense_orbit
    (f : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ)) (hf : IsOrientationPreserving f)
    (hord : addOrderOf (rotationNumber f hf) = 0)
    (hdense : ∃ z : AddCircle (1 : ℝ), Dense (Set.range fun n : ℕ => f^[n] z)) :
    ∃ h : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ),
      IsOrientationPreserving h ∧
      ∀ z : AddCircle (1 : ℝ), h (f z) = h z + rotationNumber f hf := by
  rcases hf with ⟨F, rfl⟩
  rw [rotationNumber_toCircleHomeomorph] at hord ⊢
  have hτ : Irrational (F : CircleDeg1Lift).translationNumber := by
    intro ⟨r, hr⟩
    have hfin : IsOfFinAddOrder (circleRotationNumber F) := by
      rw [circleRotationNumber, AddCircle.isOfFinAddOrder_iff_exists_rat_eq_div]
      exact ⟨r, by simpa [div_one] using hr⟩
    exact (addOrderOf_pos_iff.mpr hfin).ne' hord
  obtain ⟨H, _, _, hHsemi, _⟩ := exists_continuous_semiconj_translation F hτ
  exact ((tfae_minimal_conj_irrational_rotation F hτ hHsemi).out 1 5).mp hdense

end TruthMines.Core.Dynamics.CircleRotation
