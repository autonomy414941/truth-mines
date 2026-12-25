/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.WhittakerGridSupport
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# Actual compact row tests in integral chamber coordinates

The Schwartz–Bruhat factor depends only on the last (central) coordinate.
It vanishes below a common lower bound and is constant above a common
threshold, uniformly over a compact family of nonzero rows.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.RankinSelberg

open Matrix Filter NumberField Topology Representation
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open Finset Whittaker

theorem chamberExponent_last {n : ℕ} (b : Fin (n+1) → ℤ) :
    chamberExponent b (Fin.last n) = b (Fin.last n) := by
  rw [chamberExponent, sum_eq_single (Fin.last n)]
  · simp
  · intro i _ hi
    have hh : ¬(Fin.last n).val ≤ i.val := by
      intro h
      apply hi
      apply Fin.ext
      change i.val = n
      change n ≤ i.val at h
      have hiLt := i.isLt
      omega
    rw [ite_eq_right hh]
  · simp

/-- The root-difference and central coordinate map is invertible on
all integer diagonal labels. -/
def chamberDifferences {n : ℕ} (b : Fin (n+1) → ℤ) : Fin (n+1) → ℤ :=
  Fin.lastCases (b (Fin.last n)) (fun i => b i.castSucc - b i.succ)

theorem chamberExponent_differences {n : ℕ} (b : Fin (n+1) → ℤ) :
    chamberExponent (chamberDifferences b) = b := by
  funext i
  induction i using Fin.reverseInduction with
  | last => simp [chamberExponent_last, chamberDifferences]
  | cast i ih =>
    have h := chamberExponent_difference (chamberDifferences b) i
    rw [ih] at h
    rw [show chamberDifferences b i.castSucc = b i.castSucc - b i.succ from by
      simp [chamberDifferences]] at h
    omega

theorem chamberDifferences_exponent {n : ℕ} (b : Fin (n+1) → ℤ) :
    chamberDifferences (chamberExponent b) = b := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [chamberDifferences, chamberExponent_last]
  · simp [chamberDifferences, chamberExponent_difference]

/-- Reindexing the complete integer torus by the root and central data. -/
def chamberExponentEquiv (n : ℕ) : (Fin (n+1) → ℤ) ≃ (Fin (n+1) → ℤ) where
  toFun := chamberExponent
  invFun := chamberDifferences
  left_inv := chamberDifferences_exponent
  right_inv := chamberExponent_differences

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K)

local notation "Fv" => Place.Completion (Place.fin v)

theorem lastMatrixRow_chamber_mul {n : ℕ} (b : Fin (n+1) → ℤ)
    (k : FinitePlaceGL (n+1) v) :
    lastMatrixRow (Gn.diag (chamberCoordinates v b) * k) =
      ((v.uniformizer ^ b (Fin.last n) : Fvˣ).val) • lastMatrixRow k := by
  funext j
  change ((Gn.diag (chamberCoordinates v b)).val * k.val) (Fin.last n) j =
    _ * k.val (Fin.last n) j
  rw [Gn.val_diag, Matrix.diagonal_mul, chamberCoordinates, chamberExponent_last]

/-- Compactness and nonzero row norm provide cutoffs for every member
of a compact family, with no fixed-model or spherical assumption. -/
theorem exists_chamberRowTest_cutoffs {n : ℕ}
    (Φ : (Fin (n+1) → Fv) → ℂ) (hΦ : IsLocallyConstant Φ) (hΦc : HasCompactSupport Φ)
    (S : Set (Fin (n+1) → Fv)) (hS : IsCompact S) (hn : S.Nonempty) (h0 : 0 ∉ S) :
    ∃ L T : ℤ, L ≤ T ∧
      (∀ r ∈ S, ∀ b : ℤ, b < L → Φ (((v.uniformizer ^ b : Fvˣ).val) • r) = 0) ∧
      (∀ r ∈ S, ∀ b : ℤ, T ≤ b → Φ (((v.uniformizer ^ b : Fvˣ).val) • r) = Φ 0) := by
  obtain ⟨r₀, hr₀, hmin⟩ := hS.exists_isMinOn hn continuous_norm.continuousOn
  obtain ⟨r₁, hr₁, hmax⟩ := hS.exists_isMaxOn hn continuous_norm.continuousOn
  have hr₀pos : 0 < ‖r₀‖ := norm_pos_iff.mpr (fun he => h0 (he ▸ hr₀))
  have hr₁pos : 0 < ‖r₁‖ := norm_pos_iff.mpr (fun he => h0 (he ▸ hr₁))
  obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Fin (n+1) → Fv)).1
    hΦc.isBounded
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
    (((IsLocallyConstant.iff_isOpen_fiber_apply.1 hΦ) 0).mem_nhds (show (0 : Fin (n+1) → Fv) ∈ Φ ⁻¹' {Φ 0} from by simp))
  have hnπ (b : ℤ) : ‖(v.uniformizer ^ b : Fvˣ).val‖ = v.step ^ (-b) := by
    rw [Units.val_zpow_eq_zpow_val, norm_zpow,
      show ‖(v.uniformizer : Fv)‖ = v.step⁻¹ by
        simpa only [v.ord_uniformizer, _root_.zpow_neg_one] using v.norm_eq v.uniformizer,
      _root_.inv_zpow, ← _root_.zpow_neg]
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (M / ‖r₀‖) v.one_lt_step
  have hlarge : M < v.step ^ N * ‖r₀‖ := (div_lt_iff₀ hr₀pos).1 hN
  obtain ⟨N', hN'⟩ := pow_unbounded_of_one_lt (‖r₁‖ / δ) v.one_lt_step
  have hsmall : v.step ^ (-(N' : ℤ)) * ‖r₁‖ < δ := by
    rw [_root_.zpow_neg, zpow_natCast, ← div_eq_inv_mul]
    apply (div_lt_iff₀ (pow_pos v.step_pos _)).2
    simpa [mul_comm] using (div_lt_iff₀ hδ).1 hN'
  refine ⟨-(N : ℤ), (N' : ℤ), by omega, ?_, ?_⟩
  · intro r hr b hb
    by_contra h
    have hh : ‖((v.uniformizer ^ b : Fvˣ).val) • r‖ ≤ M := by
      have hs : ((v.uniformizer ^ b : Fvˣ).val) • r ∈ tsupport Φ :=
        subset_tsupport _ h
      simpa [Metric.mem_closedBall, dist_zero_right] using hM hs
    rw [norm_smul, hnπ] at hh
    have hb' : v.step ^ (N : ℤ) ≤ v.step ^ (-b) :=
      (zpow_right_mono₀ v.one_lt_step.le) (by omega)
    rw [zpow_natCast] at hb'
    have he : v.step ^ N * ‖r₀‖ ≤ v.step ^ (-b) * ‖r‖ :=
      mul_le_mul hb' (hmin hr) (norm_nonneg _) (zpow_nonneg v.step_pos.le _)
    exact (hlarge.not_ge (he.trans hh))
  · intro r hr b hb
    apply hball
    rw [Metric.mem_ball, dist_zero_right, norm_smul, hnπ]
    apply lt_of_le_of_lt _ hsmall
    exact mul_le_mul ((zpow_right_mono₀ v.one_lt_step.le) (by omega : -b ≤ -(N' : ℤ)))
      (hmax hr) (norm_nonneg _) (zpow_nonneg v.step_pos.le _)

end TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
