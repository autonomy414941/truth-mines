/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Adapted and generalized for Truth Mines (2026).
Released under Apache 2.0 license as described in TruthMines/Core/LICENSE-APACHE.
SPDX-License-Identifier: Apache-2.0

Provenance: Adapted from `Minimal/Lemma2Setup.lean`, `Minimal/Lemma2Reach.lean`,
`Minimal/Lemma2Split.lean`, and `Minimal/Lemma2.lean` in
https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces
(Lean 4.34.1 → Lean 4.35.0), retaining the Mathlib proof-tracking attribution on
`norm_mul_le_of_le`, and generalized to cubic polynomial ideals `I1K 3` with both 2-root and
3-root DFT coupled-block steps (`step_two_root`, `step_three_root`), prescribed slot-count
divisibility `M ∣ (d + 1)`, decoupled post-dimension `ε` bounds, and boundary power-persistence
estimates for `S ^ (2 * q)` and `S ^ (3 * q)`.
-/
module

public import TruthMines.Core.OperatorTheory.CoupledBlocks.Multipliers
public import TruthMines.Core.OperatorTheory.CoupledBlocks.Slots
public import Mathlib.Analysis.Normed.Algebra.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Tactic.ComputeDegree

/-!
# Coupled-Block Inductive Steps (2-Root and 3-Root DFT Splitting in `I₁^{(3)}`)

Given a cyclic nilpotent block `(K, t)` of dimension `q ≥ 1` with `‖t‖ + τ ≤ 1`, a slot-count
modulus `M ≥ 1`, and an arbitrary positive post-dimension threshold `ε_bound : ℕ → ℝ`, constructs
either:
* `step_two_root`: a 2-root coupled block `(Pw d K, S)` of dimension `q * (d + 1)` with `M ∣ (d + 1)`,
  `ε ≤ ε_bound d`, `‖S ^ q‖ ≤ 2 * ε`, `Reach` and `Split` in `I1K 3` with constant
  `40 * LconstK 3 t * τ`, and quadratic boundary persistence
  `‖(ε⁻² • S ^ (2 * q)) (Vmap v) - Vmap (t ^ 2 v)‖ ≤ 6 * τ * ‖v‖`;
* `step_three_root`: a 3-root coupled block `(Pw d K, S)` of dimension `q * (d + 1)` with
  `M ∣ (d + 1)`, `ε ≤ ε_bound d`, `‖S ^ q‖ ≤ 2 * ε`, `Reach` and `Split` in `I1K 3` with the same
  constant `40 * LconstK 3 t * τ`, and cubic boundary persistence
  `‖(ε⁻³ • S ^ (3 * q)) (Vmap v) - Vmap (t ^ 3 v)‖ ≤ 14 * τ * ‖v‖`.
-/

@[expose] public section

open Polynomial Module
open scoped InnerProductSpace

noncomputable section

namespace TruthMines.Core.OperatorTheory.CoupledBlocks

noncomputable local instance {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] :
    NormedSpace ℂ K := InnerProductSpace.toNormedSpace

local instance {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {d : ℕ} :
    IsScalarTower ℂ (Pw d K →L[ℂ] Pw d K) (Pw d K →L[ℂ] Pw d K) :=
  ⟨fun _ _ _ => by ext; rfl⟩

local instance {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {d : ℕ} :
    SMulCommClass ℂ (Pw d K →L[ℂ] Pw d K) (Pw d K →L[ℂ] Pw d K) :=
  ⟨fun _ _ _ => by ext; simp⟩

/-! ## Ordered flag products and coupled-block nilpotency -/

private def flagProd {A : Type} [Ring A] [Algebra ℂ A] (Φ T : A) (w : ℕ → ℂ) : ℕ → A
  | 0 => 1
  | k + 1 => (Φ - w k • T) * flagProd Φ T w k

section Y

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {d : ℕ}

private def yDiag (T : K →L[ℂ] K) (u : Fin (d + 1) → ℂ) : Pw d K →L[ℂ] Pw d K :=
  coord (fun t => u t • T)

private def yOp (T : K →L[ℂ] K) (u : Fin (d + 1) → ℂ) (η : ℂ) : Pw d K →L[ℂ] Pw d K :=
  yDiag T u + η • shift d K

private theorem yOp_apply (T : K →L[ℂ] K) (u : Fin (d + 1) → ℂ) (η : ℂ) (ξ : Pw d K)
    (t : Fin (d + 1)) : yOp T u η ξ t = u t • T (ξ t) + η • shift d K ξ t := rfl

end Y

private def homog {A : Type} [Ring A] [Algebra ℂ A] (Φ T : A) (p : ℂ[X]) (k : ℕ) : A :=
  ∑ j ∈ Finset.range (k + 1), p.coeff j • (T ^ j * Φ ^ (k - j))

private theorem homog_step {A : Type} [Ring A] [Algebra ℂ A] (Φ T : A) (hc : Commute Φ T)
    (p : ℂ[X]) (k : ℕ) (hp : p.coeff (k + 1) = 0) (c : ℂ) :
    (Φ - c • T) * homog Φ T p k = homog Φ T (p * (1 - C c * X)) (k + 1) := by
  have h1 : Φ * homog Φ T p k = homog Φ T p (k + 1) := by
    unfold homog
    rw [Finset.sum_range_succ _ (k + 1), hp, zero_smul, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [mul_smul_comm, ← mul_assoc, (hc.pow_right j).eq, mul_assoc, ← pow_succ',
      Nat.succ_sub hj']
  have h2 : T * homog Φ T p k = homog Φ T (p * X) (k + 1) := by
    unfold homog
    rw [Finset.sum_range_succ' _ (k + 1), Finset.mul_sum]
    simp only [coeff_mul_X, mul_coeff_zero, coeff_X_zero, mul_zero, zero_smul, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_smul_comm, ← mul_assoc, ← pow_succ', Nat.add_sub_add_right]
  have h3 : p * (1 - C c * X) = p - C c * (p * X) := by ring
  rw [sub_mul, smul_mul_assoc, h1, h2, h3]
  unfold homog
  rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_sub, coeff_C_mul, sub_smul, mul_smul]

private theorem roots_natDegree_le (w : ℕ → ℂ) (k : ℕ) :
    (∏ i ∈ Finset.range k, (1 - C (w i) * X : ℂ[X])).natDegree ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ]
    refine natDegree_mul_le.trans (Nat.add_le_add ih ?_)
    compute_degree

private theorem flagProd_eq_homog {A : Type} [Ring A] [Algebra ℂ A] (Φ T : A)
    (hc : Commute Φ T) (w : ℕ → ℂ) (k : ℕ) :
    flagProd Φ T w k = homog Φ T (∏ i ∈ Finset.range k, (1 - C (w i) * X)) k := by
  induction k with
  | zero => simp [flagProd, homog]
  | succ k ih =>
    rw [flagProd, ih, Finset.prod_range_succ, homog_step Φ T hc]
    exact coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le (roots_natDegree_le w k))

private theorem homogenise {A : Type} [Ring A] [Algebra ℂ A] (Φ T : A) (hc : Commute Φ T) (q : ℕ)
    (hT : T ^ q = 0) (w : ℕ → ℂ) (n : ℕ)
    (hw : (X : ℂ[X]) ^ q ∣ (∏ k ∈ Finset.range n, (1 - C (w k) * X)) - 1) :
    flagProd Φ T w n = Φ ^ n := by
  rw [flagProd_eq_homog Φ T hc]
  generalize (∏ k ∈ Finset.range n, (1 - C (w k) * X : ℂ[X])) = P at hw
  rw [X_pow_dvd_iff] at hw
  have h1 : homog Φ T P n = homog Φ T 1 n := by
    unfold homog
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_or_ge j q with h | h
    · have := hw j h
      rw [coeff_sub, sub_eq_zero] at this
      rw [this]
    · rw [pow_eq_zero_of_le h hT]
      simp
  rw [h1]
  unfold homog
  rw [Finset.sum_range_succ']
  simp [coeff_one]

section NextAlg

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {d : ℕ}

private theorem yOp_commute (T : K →L[ℂ] K) (u : Fin (d + 1) → ℂ) (η : ℂ) :
    Commute (yOp T u η) (lift d T) := by
  refine ContinuousLinearMap.ext fun ξ => PiLp.ext fun t => ?_
  rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, yOp_apply, lift_apply,
    lift_apply, yOp_apply, map_add, map_smul, map_smul]
  induction t using Fin.cases with
  | zero => simp
  | succ s => simp

private theorem shift_eq_zero (ζ : Pw d K) (k : ℕ) (h : ∀ s : Fin (d + 1), s.val < k → ζ s = 0)
    (s : Fin (d + 1)) (hs : s.val < k + 1) : shift d K ζ s = 0 := by
  induction s using Fin.cases with
  | zero => rfl
  | succ s =>
    rw [shift_apply_succ]
    apply h
    simp only [Fin.val_succ] at hs
    simp only [Fin.val_castSucc]
    omega

private theorem flagProd_apply_eq_zero (T : K →L[ℂ] K) (u : Fin (d + 1) → ℂ) (η : ℂ)
    (w : ℕ → ℂ) (hw : ∀ s : Fin (d + 1), w s.val = u s) (k : ℕ) (ξ : Pw d K) :
    ∀ s : Fin (d + 1), s.val < k → flagProd (yOp T u η) (lift d T) w k ξ s = 0 := by
  induction k with
  | zero => intro s hs; omega
  | succ k ih =>
    intro s hs
    have e : flagProd (yOp T u η) (lift d T) w (k + 1) ξ s =
        u s • T (flagProd (yOp T u η) (lift d T) w k ξ s)
          + η • shift d K (flagProd (yOp T u η) (lift d T) w k ξ) s
          - w k • T (flagProd (yOp T u η) (lift d T) w k ξ s) := rfl
    rw [e, shift_eq_zero _ k ih s hs]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hs with h | h
    · rw [ih s h]; simp
    · rw [← h, hw s]; simp

private theorem yOp_pow_eq_zero (T : K →L[ℂ] K) (q : ℕ) (hT : T ^ q = 0)
    (u : Fin (d + 1) → ℂ) (η : ℂ)
    (hu : (X : ℂ[X]) ^ q ∣ (∏ t, (1 - C (u t) * X)) - 1) : yOp T u η ^ (d + 1) = 0 := by
  let w : ℕ → ℂ := fun k => if h : k < d + 1 then u ⟨k, h⟩ else 0
  have hw : ∀ s : Fin (d + 1), w s.val = u s := fun s => dif_pos s.isLt
  have h := homogenise (yOp T u η) (lift d T) (yOp_commute T u η) q
    (by rw [lift_pow, hT, lift_zero]) w (d + 1) (by
      rw [Finset.prod_range]
      simpa only [hw] using hu)
  rw [← h]
  refine ContinuousLinearMap.ext fun ξ => PiLp.ext fun t => ?_
  exact flagProd_apply_eq_zero T u η w hw (d + 1) ξ t t.isLt

private theorem yOp_pow_apply_zero' (T : K →L[ℂ] K) (u : Fin (d + 1) → ℂ)
    (η : ℂ) (ξ : Pw d K) (n : ℕ) : (yOp T u η ^ n) ξ 0 = (u 0) ^ n • (T ^ n) (ξ 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_apply, yOp_apply, ih, shift_apply_zero, smul_zero,
      add_zero, map_smul, smul_smul, pow_succ' (u 0), pow_succ' T, ContinuousLinearMap.mul_apply]

private theorem yOp_pow_apply_zero (T : K →L[ℂ] K) (q : ℕ) (hT : T ^ q = 0)
    (u : Fin (d + 1) → ℂ) (η : ℂ) (ξ : Pw d K) : (yOp T u η ^ q) ξ 0 = 0 := by
  rw [yOp_pow_apply_zero', hT]
  simp

private theorem yOp_sing_last (T : K →L[ℂ] K) (u : Fin (d + 1) → ℂ) (η : ℂ) (v : K) :
    yOp T u η (sing (Fin.last d) v) = sing (Fin.last d) (u (Fin.last d) • T v) := by
  refine PiLp.ext fun t => ?_
  have hs : shift d K (sing (Fin.last d) v) t = 0 := by
    induction t using Fin.cases with
    | zero => rfl
    | succ s => rw [shift_apply_succ, sing_apply_ne (Fin.castSucc_lt_last s).ne]
  rw [yOp_apply, hs, smul_zero, add_zero]
  by_cases h : t = Fin.last d
  · subst h; rw [sing_apply_self, sing_apply_self]
  · rw [sing_apply_ne h, sing_apply_ne h, map_zero, smul_zero]

private theorem yOp_pow_sing_last' (T : K →L[ℂ] K) (u : Fin (d + 1) → ℂ)
    (η : ℂ) (v : K) (n : ℕ) : (yOp T u η ^ n) (sing (Fin.last d) v) =
      sing (Fin.last d) ((u (Fin.last d)) ^ n • (T ^ n) v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_apply, ih, yOp_sing_last, map_smul T, smul_smul,
      pow_succ' (u _), pow_succ' T, ContinuousLinearMap.mul_apply]

private theorem yOp_pow_sing_last (T : K →L[ℂ] K) (q : ℕ) (hT : T ^ q = 0)
    (u : Fin (d + 1) → ℂ) (η : ℂ) (v : K) : (yOp T u η ^ q) (sing (Fin.last d) v) = 0 := by
  rw [yOp_pow_sing_last', hT]
  simp

private theorem yOp_pow_sing_zero (T : K →L[ℂ] K) (u : Fin (d + 1) → ℂ) (η : ℂ) (x0 : K)
    (i : ℕ) : (∀ s : Fin (d + 1), i < s.val → (yOp T u η ^ i) (sing 0 x0) s = 0) ∧
      ∀ s : Fin (d + 1), s.val = i → (yOp T u η ^ i) (sing 0 x0) s = η ^ i • x0 := by
  induction i with
  | zero =>
    constructor
    · intro s hs
      rw [pow_zero, ContinuousLinearMap.one_apply]
      exact sing_apply_ne (by rintro rfl; simp at hs) _
    · intro s hs
      have : s = 0 := Fin.ext hs
      subst this
      simp
  | succ i ih =>
    obtain ⟨h1, h2⟩ := ih
    constructor
    · intro s hs
      rw [pow_succ', ContinuousLinearMap.mul_apply, yOp_apply, h1 s (by omega)]
      induction s using Fin.cases with
      | zero => simp
      | succ s =>
        simp only [Fin.val_succ] at hs
        rw [shift_apply_succ, h1 _ (by simp only [Fin.val_castSucc]; omega)]
        simp
    · intro s hs
      rw [pow_succ', ContinuousLinearMap.mul_apply, yOp_apply, h1 s (by omega)]
      induction s using Fin.cases with
      | zero => simp at hs
      | succ s =>
        simp only [Fin.val_succ] at hs
        rw [shift_apply_succ, h2 _ (by simp only [Fin.val_castSucc]; omega), smul_smul,
          pow_succ' η]
        simp

private theorem sum_sing (ξ : Pw d K) : ∑ s, sing s (ξ s) = ξ := by
  refine PiLp.ext fun t => ?_
  have : (∑ s, sing s (ξ s) : Pw d K) t = ∑ s, (sing s (ξ s) : Pw d K) t :=
    map_sum (prj t) (fun s => (sing s (ξ s) : Pw d K)) Finset.univ
  rw [this, Finset.sum_eq_single t]
  · exact sing_apply_self _ _
  · intro s _ hs
    exact sing_apply_ne hs.symm _
  · simp

private theorem span_lift_yOp (T : K →L[ℂ] K) (q : ℕ) (x0 : K)
    (hx0 : Submodule.span ℂ (Set.range fun a : Fin q => (T ^ (a : ℕ)) x0) = ⊤)
    (u : Fin (d + 1) → ℂ) (η : ℂ) (hη : η ≠ 0) :
    Submodule.span ℂ (Set.range fun p : Fin q × Fin (d + 1) =>
      (lift d T ^ (p.1 : ℕ)) ((yOp T u η ^ (p.2 : ℕ)) (sing 0 x0))) = ⊤ := by
  set W := Submodule.span ℂ (Set.range fun p : Fin q × Fin (d + 1) =>
      (lift d T ^ (p.1 : ℕ)) ((yOp T u η ^ (p.2 : ℕ)) (sing 0 x0))) with hW
  have key : ∀ n : ℕ, ∀ i : Fin (d + 1), i.val = n → ∀ v : K, (sing i v : Pw d K) ∈ W := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro i hi
      have hgen : ∀ a : Fin q, (sing i ((T ^ (a : ℕ)) x0) : Pw d K) ∈ W := by
        intro a
        set ζ : Pw d K := (lift d T ^ (a : ℕ)) ((yOp T u η ^ (i : ℕ)) (sing 0 x0)) with hζ
        have hζW : ζ ∈ W := Submodule.subset_span ⟨(a, i), rfl⟩
        have hζs : ∀ s, ζ s = (T ^ (a : ℕ)) ((yOp T u η ^ (i : ℕ)) (sing 0 x0) s) := by
          intro s
          rw [hζ, lift_pow, lift_apply]
        have hrest : ∑ s ∈ Finset.univ.erase i, (sing s (ζ s) : Pw d K) ∈ W := by
          refine Submodule.sum_mem _ fun s hs => ?_
          have hne : s.val ≠ i.val := fun h => (Finset.ne_of_mem_erase hs) (Fin.ext h)
          rcases lt_or_gt_of_ne hne with h | h
          · exact ih s.val (hi ▸ h) s rfl _
          · rw [hζs, (yOp_pow_sing_zero T u η x0 i).1 s h, map_zero, map_zero]
            exact W.zero_mem
        have hsum := sum_sing ζ
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hsum
        have h1 : (sing i (ζ i) : Pw d K) ∈ W := by
          rw [eq_sub_of_add_eq hsum]
          exact W.sub_mem hζW hrest
        rw [hζs, (yOp_pow_sing_zero T u η x0 i).2 i rfl, map_smul, map_smul] at h1
        exact (W.smul_mem_iff (pow_ne_zero _ hη)).mp h1
      intro v
      have hv : v ∈ Submodule.span ℂ (Set.range fun a : Fin q => (T ^ (a : ℕ)) x0) := by
        rw [hx0]; exact Submodule.mem_top
      induction hv using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨a, rfl⟩ := hx
        exact hgen a
      | zero => rw [map_zero]; exact W.zero_mem
      | add x y _ _ hx hy => rw [map_add]; exact W.add_mem hx hy
      | smul c x _ hx => rw [map_smul]; exact W.smul_mem c hx
  rw [eq_top_iff]
  intro ξ _
  rw [← sum_sing ξ]
  exact Submodule.sum_mem _ fun s _ => key s.val s rfl _

end NextAlg

private theorem exists_chain {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (L Φ : E →L[ℂ] E) (q D : ℕ) (hq : 1 ≤ q) (_hD : 1 ≤ D)
    (hc : Commute Φ L) (hL : L ^ q = 0) (hΦ : Φ ^ D = 0) (hfin : finrank ℂ E = q * D) (e : E)
    (hspan : Submodule.span ℂ
      (Set.range fun p : Fin q × Fin D => (L ^ (p.1 : ℕ)) ((Φ ^ (p.2 : ℕ)) e)) = ⊤) :
    ∃ R : E →L[ℂ] E, ∀ ε : ℂ, ε ≠ 0 →
      IsBlock (L + ε • R) (q * D) ∧ (L + ε • R) ^ q = ε • Φ := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  have hcard : Fintype.card (Fin (r + 1) × Fin D) = finrank ℂ E := by
    rw [hfin, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  obtain ⟨b, hb⟩ : ∃ b : Basis (Fin (r + 1) × Fin D) ℂ E,
      ∀ p, b p = (L ^ (p.1 : ℕ)) ((Φ ^ (p.2 : ℕ)) e) :=
    ⟨basisOfTopLeSpanOfCardEqFinrank _ hspan.ge hcard, fun p => by
      rw [coe_basisOfTopLeSpanOfCardEqFinrank]⟩
  obtain ⟨R, hR⟩ : ∃ R : E →L[ℂ] E, ∀ p : Fin (r + 1) × Fin D,
      R (b p) = if (p.1 : ℕ) = r then (Φ ^ ((p.2 : ℕ) + 1)) e else 0 :=
    ⟨LinearMap.toContinuousLinearMap (b.constr ℂ fun p : Fin (r + 1) × Fin D =>
      if (p.1 : ℕ) = r then (Φ ^ ((p.2 : ℕ) + 1)) e else 0), fun p => by
      rw [LinearMap.coe_toContinuousLinearMap', Basis.constr_basis]⟩
  have h1 : ∀ a i : ℕ, a < r + 1 →
      R ((L ^ a) ((Φ ^ i) e)) = if a = r then (Φ ^ (i + 1)) e else 0 := by
    intro a i ha
    by_cases hi : i < D
    · have := hR (⟨a, ha⟩, ⟨i, hi⟩)
      rw [hb] at this
      exact this
    · have hi0 : Φ ^ i = 0 := pow_eq_zero_of_le (by omega) hΦ
      have hi1 : Φ ^ (i + 1) = 0 := pow_eq_zero_of_le (by omega) hΦ
      simp [hi0, hi1]
  refine ⟨R, fun ε hε => ?_⟩
  set T : E →L[ℂ] E := L + ε • R
  have hTapp : ∀ v, T v = L v + ε • R v := fun _ => rfl
  have hpow : ∀ (A : E →L[ℂ] E) (n : ℕ) (v : E), (A ^ (n + 1)) v = A ((A ^ n) v) := by
    intro A n v
    rw [pow_succ']
    rfl
  have h2 : ∀ a i : ℕ, a < r + 1 → (T ^ a) ((Φ ^ i) e) = (L ^ a) ((Φ ^ i) e) := by
    intro a i
    induction a with
    | zero => intro _; simp
    | succ a ih =>
      intro ha
      rw [hpow, ih (by omega), hTapp, h1 a i (by omega), if_neg (by omega), smul_zero, add_zero,
        hpow]
  have h3 : ∀ i : ℕ, (T ^ (r + 1)) ((Φ ^ i) e) = ε • (Φ ^ (i + 1)) e := by
    intro i
    rw [hpow, h2 r i (by omega), hTapp, h1 r i (by omega), if_pos rfl, ← hpow, hL]
    simp
  have h4 : T ^ (r + 1) = ε • Φ := by
    have h4l : (T ^ (r + 1)).toLinearMap = (ε • Φ).toLinearMap := by
      apply b.ext
      rintro ⟨⟨a, ha⟩, ⟨i, _⟩⟩
      rw [hb]
      change (T ^ (r + 1)) ((L ^ a) ((Φ ^ i) e)) = ε • Φ ((L ^ a) ((Φ ^ i) e))
      have e1 : (T ^ (r + 1)) ((L ^ a) ((Φ ^ i) e)) = (T ^ a) ((T ^ (r + 1)) ((Φ ^ i) e)) := by
        rw [← h2 a i ha]
        change (T ^ (r + 1) * T ^ a) _ = (T ^ a * T ^ (r + 1)) _
        rw [← pow_add, ← pow_add, add_comm]
      have e2 : Φ ((L ^ a) ((Φ ^ i) e)) = (L ^ a) ((Φ ^ (i + 1)) e) := by
        rw [hpow]
        change (Φ * L ^ a) _ = (L ^ a * Φ) _
        rw [(hc.pow_right a).eq]
      rw [e1, e2, h3, map_smul, h2 a (i + 1) ha]
    exact ContinuousLinearMap.ext fun v => LinearMap.congr_fun h4l v
  refine ⟨?_, h4⟩
  have h5 : T ^ ((r + 1) * D) = 0 := by
    rw [pow_mul, h4, _root_.smul_pow, hΦ, smul_zero]
  refine isBlock_of_cyclic (x0 := e) hfin h5 ?_
  let F : ℂ[X] →ₗ[ℂ] E :=
    { toFun := fun f => aeval T f e
      map_add' := fun f g => by simp
      map_smul' := fun c f => by simp }
  have hF : (⊤ : Submodule ℂ E) ≤ LinearMap.range F := by
    rw [← hspan, Submodule.span_le]
    rintro _ ⟨⟨⟨a, ha⟩, ⟨i, _⟩⟩, rfl⟩
    refine ⟨(ε⁻¹ ^ i) • X ^ (a + (r + 1) * i), ?_⟩
    rw [map_smul]
    change (ε⁻¹ ^ i) • aeval T (X ^ (a + (r + 1) * i) : ℂ[X]) e = (L ^ a) ((Φ ^ i) e)
    rw [map_pow, aeval_X, pow_add, pow_mul, h4, _root_.smul_pow]
    change (ε⁻¹ ^ i) • (T ^ a) ((ε ^ i) • (Φ ^ i) e) = _
    rw [map_smul, smul_smul, ← mul_pow, inv_mul_cancel₀ hε, one_pow, one_smul, h2 a i ha]
  intro ξ
  exact hF (Submodule.mem_top (x := ξ))

private theorem exists_S {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [FiniteDimensional ℂ K] {d : ℕ} (T : K →L[ℂ] K) (q : ℕ) (hT : IsBlock T q) (hq : 1 ≤ q)
    (u : Fin (d + 1) → ℂ) (hu : (X : ℂ[X]) ^ q ∣ (∏ t, (1 - C (u t) * X)) - 1)
    (η : ℂ) (hη : η ≠ 0) :
    ∃ R : Pw d K →L[ℂ] Pw d K, ∀ ε : ℂ, ε ≠ 0 →
      IsBlock (lift d T + ε • R) (q * (d + 1)) ∧ (lift d T + ε • R) ^ q = ε • yOp T u η := by
  have hT0 := hT.pow_eq_zero
  have hfin := hT.finrank_eq
  obtain ⟨x0, hcyc, -⟩ := hT
  exact exists_chain (lift d T) (yOp T u η) q (d + 1) hq (by omega)
    (yOp_commute T u η) (by rw [lift_pow, hT0, lift_zero]) (yOp_pow_eq_zero T q hT0 u η hu)
    (by rw [finrank_Pw, hfin]) (sing 0 x0)
    (span_lift_yOp T q x0 (span_pow_of_cyclic hT0 hcyc) u η hη)

/-! ## Reachability in `I1K 3` -/

section Reach

private theorem qual_reachK3 {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [FiniteDimensional ℂ K] {d : ℕ} (T : K →L[ℂ] K) (q : ℕ) (hT0 : T ^ q = 0) (hq : 1 ≤ q)
    (hd : 2 * q + 2 ≤ d) (u : Fin (d + 1) → ℂ) (η ε : ℂ) (S : Pw d K →L[ℂ] Pw d K)
    (hB : IsBlock S (q * (d + 1))) (hpow : S ^ q = ε • yOp T u η) (ξ ζ : Pw d K)
    (hξ : ξ 0 ≠ 0) (hζ : ζ (Fin.last d) ≠ 0) :
    ∃ A ∈ AlgK 3 S, ⟪ζ, A ξ⟫_ℂ ≠ 0 := by
  have hk : S ^ (q * q) = ε ^ q • yOp T u η ^ q := by
    rw [pow_mul, hpow, _root_.smul_pow]
  have hqd : 2 * (q * q) + 3 ≤ q * (d + 1) := by
    have := Nat.mul_le_mul_left q (show 2 * q + 3 ≤ d + 1 by omega)
    nlinarith
  obtain ⟨A, hA, hAξ⟩ := hB.reachK 3 (q * q) hqd ξ
    (sing (Fin.last d) (ζ (Fin.last d)))
    (fun w hw => hξ (by
      rw [← hw, hk, ContinuousLinearMap.smul_apply, PiLp.smul_apply,
        yOp_pow_apply_zero T q hT0, smul_zero]))
    (by rw [hk, ContinuousLinearMap.smul_apply, yOp_pow_sing_last T q hT0, smul_zero])
  refine ⟨A, hA, ?_⟩
  rw [hAξ, inner_sing]
  exact fun h => hζ (inner_self_eq_zero.1 h)

private theorem rescale_phaseK {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {m : ℕ} {T S : E →L[ℂ] E} (hS : S ∈ AlgK m T) {ξ η : E} (hw : ⟪η, S ξ⟫_ℂ ≠ 0) :
    ∃ S' ∈ I1K m T, 0 < (⟪η, S' ξ⟫_ℂ).re := by
  set w := ⟪η, S ξ⟫_ℂ with hwdef
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hS0 : 0 < ‖S‖ := by
    refine norm_pos_iff.2 ?_
    rintro rfl
    exact hw (by simp [hwdef])
  have hr : 0 < (‖w‖ * ‖S‖)⁻¹ := by positivity
  refine ⟨((((‖w‖ * ‖S‖)⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) w) • S, ⟨smul_mem_AlgK _ hS, ?_⟩, ?_⟩
  · rw [norm_smul, norm_mul, Complex.norm_real, Complex.norm_conj, Real.norm_of_nonneg hr.le]
    apply le_of_eq
    field_simp
  · rw [ContinuousLinearMap.smul_apply, inner_smul_right, ← hwdef, mul_assoc,
      Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    positivity

private theorem reach_of_qualK {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] (m : ℕ)
    (T : E →L[ℂ] E) (Pm Pp : E →L[ℂ] F)
    (h : ∀ ξ η : E, Pm ξ ≠ 0 → Pp η ≠ 0 → ∃ S ∈ AlgK m T, ⟪η, S ξ⟫_ℂ ≠ 0) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ ξ η : E, ‖ξ‖ ≤ 2 → ‖η‖ ≤ 2 → 1 / 2 ≤ ‖Pm ξ‖ → 1 / 2 ≤ ‖Pp η‖ →
      ∃ S ∈ I1K m T, μ ≤ (⟪η, S ξ⟫_ℂ).re := by
  have := FiniteDimensional.proper ℂ E
  let A : Set (E × E) := (Metric.closedBall (0 : E) 2 ×ˢ Metric.closedBall (0 : E) 2) ∩
    ({z | 1 / 2 ≤ ‖Pm z.1‖} ∩ {z | 1 / 2 ≤ ‖Pp z.2‖})
  have hA : IsCompact A := by
    refine ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).inter_right
      (IsClosed.inter ?_ ?_)
    · exact isClosed_le continuous_const (by fun_prop)
    · exact isClosed_le continuous_const (by fun_prop)
  let U : ℕ → Set (E × E) := fun n =>
    {z | ∃ S ∈ I1K m T, 1 / ((n : ℝ) + 1) < (⟪z.2, S z.1⟫_ℂ).re}
  have hUo : ∀ n, IsOpen (U n) := by
    intro n
    rw [isOpen_iff_forall_mem_open]
    rintro z ⟨S, hS, hz⟩
    refine ⟨{z | 1 / ((n : ℝ) + 1) < (⟪z.2, S z.1⟫_ℂ).re}, fun y hy => ⟨S, hS, hy⟩, ?_, hz⟩
    exact isOpen_lt continuous_const (by fun_prop)
  have hmono : Monotone U := by
    rintro i j hij z ⟨S, hS, hz⟩
    have hdiv : 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
    exact ⟨S, hS, lt_of_le_of_lt hdiv hz⟩
  have hcov : A ⊆ ⋃ n, U n := by
    rintro z ⟨-, h1, h2⟩
    have h1' : Pm z.1 ≠ 0 := by
      intro h0
      change 1 / 2 ≤ ‖Pm z.1‖ at h1
      rw [h0, norm_zero] at h1
      linarith
    have h2' : Pp z.2 ≠ 0 := by
      intro h0
      change 1 / 2 ≤ ‖Pp z.2‖ at h2
      rw [h0, norm_zero] at h2
      linarith
    obtain ⟨S, hS, hw⟩ := h _ _ h1' h2'
    obtain ⟨S', hS', hpos⟩ := rescale_phaseK hS hw
    obtain ⟨n, hn'⟩ := exists_nat_one_div_lt hpos
    exact Set.mem_iUnion.2 ⟨n, S', hS', hn'⟩
  obtain ⟨n, hn⟩ := hA.elim_directed_cover U hUo hcov hmono.directed_le
  refine ⟨1 / ((n : ℝ) + 1), by positivity, fun ξ η hξ hη h1 h2 => ?_⟩
  obtain ⟨S, hS, hlt⟩ :=
    hn (show (ξ, η) ∈ A from ⟨⟨by simpa using hξ, by simpa using hη⟩, h1, h2⟩)
  exact ⟨S, hS, hlt.le⟩

end Reach

/-! ## Cubic DFT Split and boundary power persistence -/

section NormAlgebra

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

-- The following proof tracks that of `norm_mul_le_of_le` in Mathlib,
-- Mathlib/Analysis/Normed/Ring/Basic.lean:
--   Copyright (c) 2018 Patrick Massot. All rights reserved.
--   Released under Apache 2.0 license as described in the file LICENSE.
--   Authors: Patrick Massot, Johannes Hölzl
theorem norm_mul_le_of_le {A B : E →L[ℂ] E} {a b : ℝ} (ha : ‖A‖ ≤ a) (hb : ‖B‖ ≤ b) :
    ‖A * B‖ ≤ a * b :=
  (norm_mul_le A B).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))

private theorem norm_mul_sub_mul_le (A B W W' : E →L[ℂ] E) {a c w δ : ℝ} (hA : ‖A‖ ≤ a)
    (hAB : ‖A - B‖ ≤ c) (hW : ‖W - W'‖ ≤ δ) (hW' : ‖W'‖ ≤ w) :
    ‖A * W - B * W'‖ ≤ a * δ + c * w := by
  have : A * W - B * W' = A * (W - W') + (A - B) * W' := by rw [mul_sub, sub_mul]; abel
  rw [this]
  refine (norm_add_le _ _).trans ?_
  have k1 := norm_mul_le_of_le hA hW
  have k2 := norm_mul_le_of_le hAB hW'
  linarith

private theorem norm_sq_sub_sq_le (y Z : E →L[ℂ] E) {τ : ℝ} (hy : ‖y‖ ≤ 2) (hZ : ‖Z‖ ≤ 1)
    (hyZ : ‖y - Z‖ ≤ 2 * τ) : ‖y ^ 2 - Z ^ 2‖ ≤ 6 * τ := by
  have hid : y ^ 2 - Z ^ 2 = y * (y - Z) + (y - Z) * Z := by
    rw [sq, sq, mul_sub, sub_mul]; abel
  rw [hid]
  refine (norm_add_le _ _).trans ?_
  have k1 := norm_mul_le_of_le hy hyZ
  have k2 := norm_mul_le_of_le hyZ hZ
  linarith

private theorem norm_cube_sub_cube_le (y Z : E →L[ℂ] E) {τ : ℝ} (hy : ‖y‖ ≤ 2) (hZ : ‖Z‖ ≤ 1)
    (hyZ : ‖y - Z‖ ≤ 2 * τ) : ‖y ^ 3 - Z ^ 3‖ ≤ 14 * τ := by
  have hsq := norm_sq_sub_sq_le y Z hy hZ hyZ
  have hZ2 : ‖Z ^ 2‖ ≤ 1 := norm_pow_le_one Z hZ 2
  have hid : y ^ 3 - Z ^ 3 = (y ^ 2 - Z ^ 2) * y + Z ^ 2 * (y - Z) := by
    simp only [pow_succ, pow_zero, one_mul, sub_mul, mul_sub]; abel
  rw [hid]
  refine (norm_add_le _ _).trans ?_
  have k1 := norm_mul_le_of_le hsq hy
  have k2 := norm_mul_le_of_le hZ2 hyZ
  linarith

private theorem norm_Sy2_sub_xZ2_le (y Z S x : E →L[ℂ] E) {τ : ℝ} (hy : ‖y‖ ≤ 2) (hZ : ‖Z‖ ≤ 1)
    (hS1 : ‖S‖ ≤ 1) (hyZ : ‖y - Z‖ ≤ 2 * τ) (hS : ‖S - x‖ ≤ τ) :
    ‖S * y ^ 2 - x * Z ^ 2‖ ≤ 7 * τ := by
  have hsq := norm_sq_sub_sq_le y Z hy hZ hyZ
  have hZ2 : ‖Z ^ 2‖ ≤ 1 := norm_pow_le_one Z hZ 2
  have := norm_mul_sub_mul_le S x (y ^ 2) (Z ^ 2) hS1 hS hsq hZ2
  linarith

private theorem norm_S2y_sub_x2Z_le (y Z S x : E →L[ℂ] E) {τ : ℝ} (hZ : ‖Z‖ ≤ 1)
    (hS1 : ‖S‖ ≤ 1) (hx1 : ‖x‖ ≤ 1) (hyZ : ‖y - Z‖ ≤ 2 * τ) (hS : ‖S - x‖ ≤ τ) :
    ‖S ^ 2 * y - x ^ 2 * Z‖ ≤ 4 * τ := by
  have hS2 : ‖S ^ 2‖ ≤ 1 := norm_pow_le_one S hS1 2
  have hSx2 : ‖S ^ 2 - x ^ 2‖ ≤ 2 * τ := by
    have hid : S ^ 2 - x ^ 2 = S * (S - x) + (S - x) * x := by
      rw [sq, sq, mul_sub, sub_mul]; abel
    rw [hid]
    refine (norm_add_le _ _).trans ?_
    have k1 := norm_mul_le_of_le hS1 hS
    have k2 := norm_mul_le_of_le hS hx1
    linarith
  have := norm_mul_sub_mul_le (S ^ 2) (x ^ 2) y Z hS2 hSx2 hyZ hZ
  linarith

end NormAlgebra

section SplitK3

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K] {d : ℕ}

private def x3E (d : ℕ) (t : K →L[ℂ] K) (s : Fin (d + 1)) : Pw d K →L[ℂ] Pw d K :=
  coord (fun j => if j = s then t ^ 3 else 0)

omit [FiniteDimensional ℂ K] in
private theorem norm_x3E_le (t : K →L[ℂ] K) (ht : ‖t‖ ≤ 1) (s : Fin (d + 1)) :
    ‖x3E d t s‖ ≤ 1 := by
  refine norm_coord_le _ 1 fun j => ?_
  split_ifs
  · exact norm_pow_le_one t ht 3
  · simp

omit [FiniteDimensional ℂ K] in
private theorem norm_yOp_le_two (t : K →L[ℂ] K) (ht : ‖t‖ ≤ 1) (u : Fin (d + 1) → ℂ)
    (hu : ∀ j, ‖u j‖ ≤ 1) (η : ℂ) (hη : ‖η‖ ≤ 1) : ‖yOp t u η‖ ≤ 2 := by
  unfold yOp yDiag
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖coord (fun j => u j • t)‖ ≤ 1 := by
    refine norm_coord_le _ 1 fun j => ?_
    rw [norm_smul]
    exact (mul_le_mul (hu j) ht (norm_nonneg _) zero_le_one).trans (by norm_num)
  have h2 : ‖η • shift d K‖ ≤ 1 :=
    (norm_smul_le η (shift d K)).trans ((mul_le_mul hη norm_shift_le (norm_nonneg _)
      zero_le_one).trans (by norm_num))
  linarith

omit [FiniteDimensional ℂ K] in
/-- Unified normalization step in `I1K 3`: given `Wp, Wm ∈ AlgK 3 S` approximating `x³ E_last` and
`x³ E_0` within `9 * τ`, builds `G ∈ I1K 3 S` within `40 * L * τ` of `sepOp d Ap Am`. -/
private theorem finish_split_K3 (hd : 1 ≤ d) (t : K →L[ℂ] K) (ht : ‖t‖ ≤ 1) (τ : ℝ) (hτ : 0 ≤ τ)
    (S Wp Wm : Pw d K →L[ℂ] Pw d K) (hS : ‖S - lift d t‖ ≤ τ) (hS1 : ‖S‖ ≤ 1)
    (hWp_mem : Wp ∈ AlgK 3 S) (hWm_mem : Wm ∈ AlgK 3 S)
    (hWp : ‖Wp - x3E d t (Fin.last d)‖ ≤ 9 * τ) (hWm : ‖Wm - x3E d t 0‖ ≤ 9 * τ)
    (L : ℝ) (hL : CoeffBoundK 3 t L) (Ap Am : K →L[ℂ] K)
    (hAp : Ap ∈ I1K 3 t) (hAm : Am ∈ I1K 3 t) :
    ∃ G ∈ I1K 3 S, ‖G - sepOp d Ap Am‖ ≤ 40 * L * τ := by
  have hL1 : 1 ≤ L := hL.1
  have hL0 : 0 ≤ L := by linarith
  have hx : ‖lift d t‖ ≤ 1 := (norm_lift_le t).trans ht
  have one_sign : ∀ (W : Pw d K →L[ℂ] Pw d K) (s : Fin (d + 1)) (A : K →L[ℂ] K) (p : ℂ[X]),
      W ∈ AlgK 3 S → ‖W - x3E d t s‖ ≤ 9 * τ → l1 p + ell p ≤ L →
      A = aeval t (X ^ 3 * p) →
      aeval S p * W ∈ AlgK 3 S ∧
        ‖aeval S p * W - coord (fun j => if j = s then A else 0)‖ ≤ 10 * L * τ := by
    intro W s A p hWm' hWn hp hA
    refine ⟨aeval_mul_mem_AlgK p hWm', ?_⟩
    have hC : coord (fun j => if j = s then A else 0) = aeval (lift d t) p * x3E d t s := by
      rw [aeval_lift]
      unfold lift x3E
      rw [coord_mul]
      refine coord_congr fun j => ?_
      split_ifs
      · rw [hA, mul_comm (X ^ 3) p, map_mul, map_pow, aeval_X]
      · rw [mul_zero]
    rw [hC]
    have h := norm_mul_sub_mul_le (aeval S p) (aeval (lift d t) p) W (x3E d t s)
      (norm_aeval_le_of_coeff hp S hS1) (norm_aeval_sub_le_of_coeff hp S (lift d t) hS1 hx)
      hWn (norm_x3E_le t ht s)
    have k3 : L * ‖S - lift d t‖ * 1 ≤ L * τ := by
      rw [mul_one]; exact mul_le_mul_of_nonneg_left hS hL0
    linarith
  obtain ⟨pp, hpp, hppL⟩ := hL.2 Ap hAp
  obtain ⟨pm, hpm, hpmL⟩ := hL.2 Am hAm
  obtain ⟨hGp, hGp'⟩ := one_sign Wp (Fin.last d) Ap pp hWp_mem hWp hppL hpp
  obtain ⟨hGm, hGm'⟩ := one_sign Wm 0 Am pm hWm_mem hWm hpmL hpm
  set Gp := aeval S pp * Wp
  set Gm := aeval S pm * Wm
  set Cp : Pw d K →L[ℂ] Pw d K := coord (fun j => if j = Fin.last d then Ap else 0)
  set Cm : Pw d K →L[ℂ] Pw d K := coord (fun j => if j = 0 then Am else 0)
  set C := sepOp d Ap Am
  have hC : C = Cp + Cm := by
    simp only [C, Cp, Cm, sepOp, coord_add]
    refine coord_congr fun j => ?_
    by_cases hl : j = Fin.last d
    · subst hl; simp [(zero_ne_last hd).symm]
    · simp [hl]
  set β : ℝ := 20 * L * τ
  have hβ : 0 ≤ β := by positivity
  have hG0C : ‖(Gp + Gm) - C‖ ≤ β := by
    have : Gp + Gm - C = (Gp - Cp) + (Gm - Cm) := by rw [hC]; abel
    rw [this]
    refine (norm_add_le _ _).trans ?_
    show _ ≤ 20 * L * τ
    linarith
  have hC1 : ‖C‖ ≤ 1 := norm_sepOp_le Ap Am 1 hAp.2 hAm.2
  have hc0 : (0 : ℝ) < 1 + β := by positivity
  set c : ℝ := (1 + β)⁻¹
  have hcβ : (c : ℂ) + (c : ℂ) * (β : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_add]
    have : c + c * β = 1 := by
      rw [show c + c * β = c * (1 + β) by ring]
      exact inv_mul_cancel₀ hc0.ne'
    rw [this, Complex.ofReal_one]
  refine ⟨(c : ℂ) • (Gp + Gm), ⟨smul_mem_AlgK _ (add_mem_AlgK hGp hGm), ?_⟩, ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ hc0, mul_one]
    have := norm_le_norm_add_norm_sub' (Gp + Gm) C
    linarith
  · have hid : (c : ℂ) • (Gp + Gm) - C = (c : ℂ) • ((Gp + Gm - C) - (β : ℂ) • C) := by
      have e1 : (c : ℂ) • ((Gp + Gm - C) - (β : ℂ) • C) =
          (c : ℂ) • (Gp + Gm) - ((c : ℂ) • C + ((c : ℂ) * (β : ℂ)) • C) := by
        rw [smul_sub, smul_sub, smul_smul]; abel
      rw [e1]
      congr 1
      refine ContinuousLinearMap.ext fun v => ?_
      rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.smul_apply, ← add_smul, hcβ, one_smul]
    rw [hid, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ hc0]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hβ]
    have : β * ‖C‖ ≤ β := mul_le_of_le_one_right hβ hC1
    show _ ≤ (1 + 20 * L * τ) * (40 * L * τ)
    nlinarith

/-! ### 2-root model operator `Zop2` and quadratic projectors `Wop2` -/

private def sigma2 (d : ℕ) (j : Fin (d + 1)) : ℂ :=
  if j = Fin.last d then 1 else if j = 0 then -1 else 0

private def Zop2 (d : ℕ) (t : K →L[ℂ] K) : Pw d K →L[ℂ] Pw d K :=
  coord (fun j => sigma2 d j • t)

private def Wop2 (y S : Pw d K →L[ℂ] Pw d K) (e : ℂ) : Pw d K →L[ℂ] Pw d K :=
  (1 / 2 : ℂ) • (S * y ^ 2 + e • (S ^ 2 * y))

private theorem sigma2_last : sigma2 d (Fin.last d) = 1 := by
  unfold sigma2; rw [if_pos rfl]

private theorem sigma2_zero (hd : 1 ≤ d) : sigma2 d 0 = -1 := by
  unfold sigma2; rw [if_neg (zero_ne_last hd), if_pos rfl]

private theorem sigma2_other {j : Fin (d + 1)} (hl : j ≠ Fin.last d) (h0 : j ≠ 0) :
    sigma2 d j = 0 := by
  unfold sigma2; rw [if_neg hl, if_neg h0]

omit [FiniteDimensional ℂ K] in
private theorem norm_Zop2_le (t : K →L[ℂ] K) (ht : ‖t‖ ≤ 1) : ‖Zop2 d t‖ ≤ 1 := by
  refine norm_coord_le _ 1 fun j => ?_
  rw [norm_smul]
  have hs : ‖sigma2 d j‖ ≤ 1 := by unfold sigma2; split_ifs <;> simp
  exact (mul_le_mul hs ht (norm_nonneg _) zero_le_one).trans (by norm_num)

omit [FiniteDimensional ℂ K] in
private theorem norm_y_sub_Zop2_le (hd : 1 ≤ d) (t : K →L[ℂ] K) (ht : ‖t‖ ≤ 1)
    (u : Fin (d + 1) → ℂ) (hu0 : u 0 = -1) (hul : u (Fin.last d) = 1) (τ : ℝ)
    (hu : ∀ j, j ≠ 0 → j ≠ Fin.last d → ‖u j‖ ≤ τ) (η : ℂ) (hη : ‖η‖ ≤ τ) :
    ‖yOp t u η - Zop2 d t‖ ≤ 2 * τ := by
  have hτ : 0 ≤ τ := (norm_nonneg _).trans hη
  have e1 : yOp t u η - Zop2 d t = coord (fun j => (u j - sigma2 d j) • t) + η • shift d K := by
    unfold yOp yDiag Zop2
    rw [add_sub_right_comm, coord_sub]
    congr 1
    exact coord_congr fun _ => (sub_smul _ _ _).symm
  rw [e1]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖coord (fun j => (u j - sigma2 d j) • t)‖ ≤ τ := by
    refine norm_coord_le _ _ fun j => ?_
    rw [norm_smul]
    refine (mul_le_of_le_one_right (norm_nonneg _) ht).trans ?_
    by_cases hl : j = Fin.last d
    · subst hl; rw [sigma2_last, hul, sub_self, norm_zero]; exact hτ
    · by_cases h0 : j = 0
      · subst h0; rw [sigma2_zero hd, hu0, sub_self, norm_zero]; exact hτ
      · rw [sigma2_other hl h0, sub_zero]; exact hu j h0 hl
  have h2 : ‖η • shift d K‖ ≤ τ :=
    (norm_smul_le η (shift d K)).trans ((mul_le_mul hη norm_shift_le (norm_nonneg _) hτ).trans
      (by simp))
  linarith

omit [FiniteDimensional ℂ K] in
private theorem Zop2_sq_Vmap (hd : 1 ≤ d) (t : K →L[ℂ] K) (v : K) :
    (Zop2 d t ^ 2) (Vmap d K v) = Vmap d K ((t ^ 2) v) := by
  unfold Zop2
  rw [coord_pow]
  refine PiLp.ext fun j => ?_
  rw [coord_apply, _root_.smul_pow]
  by_cases hl : j = Fin.last d
  · subst hl
    rw [sigma2_last, one_pow, one_smul, Vmap_apply_last hd, Vmap_apply_last hd, map_smul]
  · by_cases h0 : j = 0
    · subst h0
      rw [sigma2_zero hd, show (-1 : ℂ) ^ 2 = 1 by norm_num, one_smul,
        Vmap_apply_zero hd, Vmap_apply_zero hd, map_smul]
    · rw [Vmap_apply_ne h0 hl, Vmap_apply_ne h0 hl, ContinuousLinearMap.smul_apply, map_zero,
        smul_zero]

omit [FiniteDimensional ℂ K] in
private theorem Wop2_mem {S y : Pw d K →L[ℂ] Pw d K} {q : ℕ} (hq : 1 ≤ q) {ε : ℂ} (hε : ε ≠ 0)
    (hpow : S ^ q = ε • y) (e : ℂ) : Wop2 y S e ∈ AlgK 3 S := by
  have hy : y = ε⁻¹ • S ^ q := by rw [hpow, smul_smul, inv_mul_cancel₀ hε, one_smul]
  unfold Wop2
  refine smul_mem_AlgK _ (add_mem_AlgK ?_ (smul_mem_AlgK _ ?_))
  · rw [hy, _root_.smul_pow, mul_smul_comm, ← pow_mul, ← pow_succ',
      show q * 2 + 1 = (2 * q - 2) + 3 by omega]
    exact smul_mem_AlgK _ (pow_mem_AlgK 3 S _)
  · rw [hy, mul_smul_comm, ← pow_add, show 2 + q = (q - 1) + 3 by omega]
    exact smul_mem_AlgK _ (pow_mem_AlgK 3 S _)

omit [FiniteDimensional ℂ K] in
private theorem x3E_eq_Zop2 (t : K →L[ℂ] K) (e : ℂ) (s : Fin (d + 1))
    (hrel : ∀ j, sigma2 d j ^ 2 + e * sigma2 d j = if j = s then 2 else 0) :
    x3E d t s = (1 / 2 : ℂ) • (lift d t * Zop2 d t ^ 2 + e • (lift d t ^ 2 * Zop2 d t)) := by
  have h1 : lift d t * Zop2 d t ^ 2 + e • (lift d t ^ 2 * Zop2 d t) = (2 : ℂ) • x3E d t s := by
    unfold lift Zop2 x3E
    rw [coord_pow, coord_pow, coord_mul, coord_mul, coord_smul, coord_add, coord_smul]
    refine coord_congr fun j => ?_
    rw [_root_.smul_pow, mul_smul_comm, mul_smul_comm, smul_smul,
      ← pow_succ' t 2, ← pow_succ t 2, ← add_smul, hrel j]
    split_ifs <;> simp
  rw [h1, smul_smul]
  norm_num

omit [FiniteDimensional ℂ K] in
private theorem norm_Wop2_sub_le (hd : 1 ≤ d) (t : K →L[ℂ] K) (ht : ‖t‖ ≤ 1)
    (u : Fin (d + 1) → ℂ) (hu0 : u 0 = -1) (hul : u (Fin.last d) = 1) (τ : ℝ) (hτ1 : τ ≤ 1)
    (hu : ∀ j, j ≠ 0 → j ≠ Fin.last d → ‖u j‖ ≤ τ) (η : ℂ) (hη : ‖η‖ ≤ τ)
    (S : Pw d K →L[ℂ] Pw d K) (hS : ‖S - lift d t‖ ≤ τ) (hS1 : ‖S‖ ≤ 1)
    (e : ℂ) (he : ‖e‖ = 1) (s : Fin (d + 1))
    (hrel : ∀ j, sigma2 d j ^ 2 + e * sigma2 d j = if j = s then 2 else 0) :
    ‖Wop2 (yOp t u η) S e - x3E d t s‖ ≤ 9 * τ := by
  have hτ : 0 ≤ τ := (norm_nonneg _).trans hη
  have hu1 : ∀ j, ‖u j‖ ≤ 1 := by
    intro j
    by_cases h0 : j = 0
    · rw [h0, hu0]; simp
    · by_cases hl : j = Fin.last d
      · rw [hl, hul]; simp
      · exact (hu j h0 hl).trans hτ1
  have hy := norm_yOp_le_two t ht u hu1 η (hη.trans hτ1)
  have hZ := norm_Zop2_le (d := d) t ht
  have hx := (norm_lift_le (d := d) t).trans ht
  have hyZ := norm_y_sub_Zop2_le hd t ht u hu0 hul τ hu η hη
  have k1 := norm_Sy2_sub_xZ2_le (yOp t u η) (Zop2 d t) S (lift d t) hy hZ hS1 hyZ hS
  have k2 := norm_S2y_sub_x2Z_le (yOp t u η) (Zop2 d t) S (lift d t) hZ hS1 hx hyZ hS
  rw [x3E_eq_Zop2 t e s hrel, Wop2]
  have hid : (1 / 2 : ℂ) • (S * yOp t u η ^ 2 + e • (S ^ 2 * yOp t u η)) -
      (1 / 2 : ℂ) • (lift d t * Zop2 d t ^ 2 + e • (lift d t ^ 2 * Zop2 d t)) =
      (1 / 2 : ℂ) • ((S * yOp t u η ^ 2 - lift d t * Zop2 d t ^ 2) +
        e • (S ^ 2 * yOp t u η - lift d t ^ 2 * Zop2 d t)) := by
    simp only [smul_add, smul_sub]; abel
  rw [hid, norm_smul]
  have hn : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  rw [hn]
  have h3 := norm_add_le (S * yOp t u η ^ 2 - lift d t * Zop2 d t ^ 2)
    (e • (S ^ 2 * yOp t u η - lift d t ^ 2 * Zop2 d t))
  rw [norm_smul, he, one_mul] at h3
  linarith

/-! ### 3-root DFT model operator `Zop3` and cubic projectors `Wop3` -/

private def slot1 (d : ℕ) (hd2 : 2 ≤ d) : Fin (d + 1) := ⟨1, by omega⟩

private theorem slot1_ne_zero (hd2 : 2 ≤ d) : slot1 d hd2 ≠ 0 := by
  intro h; have := congrArg Fin.val h; simp [slot1] at this

private theorem slot1_ne_last (hd2 : 2 ≤ d) : slot1 d hd2 ≠ Fin.last d := by
  intro h; have := congrArg Fin.val h; simp [slot1] at this; omega

private def sigma3 (d : ℕ) (hd2 : 2 ≤ d) (j : Fin (d + 1)) : ℂ :=
  if j = Fin.last d then 1 else if j = 0 then ω3 else if j = slot1 d hd2 then ω3 ^ 2 else 0

private def Zop3 (d : ℕ) (hd2 : 2 ≤ d) (t : K →L[ℂ] K) : Pw d K →L[ℂ] Pw d K :=
  coord (fun j => sigma3 d hd2 j • t)

private def Wop3 (y S : Pw d K →L[ℂ] Pw d K) (e : ℂ) : Pw d K →L[ℂ] Pw d K :=
  (1 / 3 : ℂ) • (y ^ 3 + e • (S * y ^ 2) + (e ^ 2) • (S ^ 2 * y))

private theorem sigma3_last (hd2 : 2 ≤ d) : sigma3 d hd2 (Fin.last d) = 1 := by
  unfold sigma3; rw [if_pos rfl]

private theorem sigma3_zero (hd2 : 2 ≤ d) : sigma3 d hd2 0 = ω3 := by
  unfold sigma3; rw [if_neg (zero_ne_last (by omega)), if_pos rfl]

private theorem sigma3_slot1 (hd2 : 2 ≤ d) : sigma3 d hd2 (slot1 d hd2) = ω3 ^ 2 := by
  unfold sigma3; rw [if_neg (slot1_ne_last hd2), if_neg (slot1_ne_zero hd2), if_pos rfl]

private theorem sigma3_other (hd2 : 2 ≤ d) {j : Fin (d + 1)} (hl : j ≠ Fin.last d)
    (h0 : j ≠ 0) (h1 : j ≠ slot1 d hd2) : sigma3 d hd2 j = 0 := by
  unfold sigma3; rw [if_neg hl, if_neg h0, if_neg h1]

omit [FiniteDimensional ℂ K] in
private theorem norm_Zop3_le (hd2 : 2 ≤ d) (t : K →L[ℂ] K) (ht : ‖t‖ ≤ 1) :
    ‖Zop3 d hd2 t‖ ≤ 1 := by
  refine norm_coord_le _ 1 fun j => ?_
  rw [norm_smul]
  have hs : ‖sigma3 d hd2 j‖ ≤ 1 := by
    unfold sigma3
    split_ifs
    · simp
    · rw [norm_ω3]
    · rw [norm_ω3_sq]
    · simp
  exact (mul_le_mul hs ht (norm_nonneg _) zero_le_one).trans (by norm_num)

omit [FiniteDimensional ℂ K] in
private theorem norm_y_sub_Zop3_le (hd2 : 2 ≤ d) (t : K →L[ℂ] K) (ht : ‖t‖ ≤ 1)
    (u : Fin (d + 1) → ℂ) (hu0 : u 0 = ω3) (hu1 : u (slot1 d hd2) = ω3 ^ 2)
    (hul : u (Fin.last d) = 1) (τ : ℝ)
    (hu : ∀ j, j ≠ 0 → j ≠ slot1 d hd2 → j ≠ Fin.last d → ‖u j‖ ≤ τ)
    (η : ℂ) (hη : ‖η‖ ≤ τ) :
    ‖yOp t u η - Zop3 d hd2 t‖ ≤ 2 * τ := by
  have hτ : 0 ≤ τ := (norm_nonneg _).trans hη
  have e1 : yOp t u η - Zop3 d hd2 t =
      coord (fun j => (u j - sigma3 d hd2 j) • t) + η • shift d K := by
    unfold yOp yDiag Zop3
    rw [add_sub_right_comm, coord_sub]
    congr 1
    exact coord_congr fun _ => (sub_smul _ _ _).symm
  rw [e1]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖coord (fun j => (u j - sigma3 d hd2 j) • t)‖ ≤ τ := by
    refine norm_coord_le _ _ fun j => ?_
    rw [norm_smul]
    refine (mul_le_of_le_one_right (norm_nonneg _) ht).trans ?_
    by_cases hl : j = Fin.last d
    · subst hl; rw [sigma3_last hd2, hul, sub_self, norm_zero]; exact hτ
    · by_cases h0 : j = 0
      · subst h0; rw [sigma3_zero hd2, hu0, sub_self, norm_zero]; exact hτ
      · by_cases hs1 : j = slot1 d hd2
        · subst hs1; rw [sigma3_slot1 hd2, hu1, sub_self, norm_zero]; exact hτ
        · rw [sigma3_other hd2 hl h0 hs1, sub_zero]; exact hu j h0 hs1 hl
  have h2 : ‖η • shift d K‖ ≤ τ :=
    (norm_smul_le η (shift d K)).trans ((mul_le_mul hη norm_shift_le (norm_nonneg _) hτ).trans
      (by simp))
  linarith

omit [FiniteDimensional ℂ K] in
private theorem Zop3_cubed_Vmap (hd2 : 2 ≤ d) (t : K →L[ℂ] K) (v : K) :
    (Zop3 d hd2 t ^ 3) (Vmap d K v) = Vmap d K ((t ^ 3) v) := by
  have hd1 : 1 ≤ d := by omega
  unfold Zop3
  rw [coord_pow]
  refine PiLp.ext fun j => ?_
  rw [coord_apply, _root_.smul_pow]
  by_cases hl : j = Fin.last d
  · subst hl
    rw [sigma3_last hd2, one_pow, one_smul, Vmap_apply_last hd1, Vmap_apply_last hd1, map_smul]
  · by_cases h0 : j = 0
    · subst h0
      rw [sigma3_zero hd2, ω3_cubed, one_smul,
        Vmap_apply_zero hd1, Vmap_apply_zero hd1, map_smul]
    · rw [Vmap_apply_ne h0 hl, Vmap_apply_ne h0 hl, ContinuousLinearMap.smul_apply, map_zero,
        smul_zero]

omit [FiniteDimensional ℂ K] in
private theorem Wop3_mem {S y : Pw d K →L[ℂ] Pw d K} {q : ℕ} (hq : 1 ≤ q) {ε : ℂ} (hε : ε ≠ 0)
    (hpow : S ^ q = ε • y) (e : ℂ) : Wop3 y S e ∈ AlgK 3 S := by
  have hy : y = ε⁻¹ • S ^ q := by rw [hpow, smul_smul, inv_mul_cancel₀ hε, one_smul]
  unfold Wop3
  refine smul_mem_AlgK _ (add_mem_AlgK (add_mem_AlgK ?_ (smul_mem_AlgK _ ?_))
    (smul_mem_AlgK _ ?_))
  · rw [hy, _root_.smul_pow, ← pow_mul, show q * 3 = (3 * q - 3) + 3 by omega]
    exact smul_mem_AlgK _ (pow_mem_AlgK 3 S _)
  · rw [hy, _root_.smul_pow, mul_smul_comm, ← pow_mul, ← pow_succ',
      show q * 2 + 1 = (2 * q - 2) + 3 by omega]
    exact smul_mem_AlgK _ (pow_mem_AlgK 3 S _)
  · rw [hy, mul_smul_comm, ← pow_add, show 2 + q = (q - 1) + 3 by omega]
    exact smul_mem_AlgK _ (pow_mem_AlgK 3 S _)

private theorem sigma3_rel_plus (hd2 : 2 ≤ d) (j : Fin (d + 1)) :
    sigma3 d hd2 j ^ 3 + 1 * sigma3 d hd2 j ^ 2 + (1 : ℂ) ^ 2 * sigma3 d hd2 j =
      if j = Fin.last d then 3 else 0 := by
  by_cases hl : j = Fin.last d
  · subst hl; rw [sigma3_last hd2, if_pos rfl]; norm_num
  · rw [if_neg hl]
    by_cases h0 : j = 0
    · subst h0; rw [sigma3_zero hd2]
      linear_combination ω3_cubed + ω3_sq_add_ω3_add_one
    · by_cases hs1 : j = slot1 d hd2
      · subst hs1; rw [sigma3_slot1 hd2]
        linear_combination (ω3 ^ 3 + ω3 + 1) * ω3_cubed + ω3_sq_add_ω3_add_one
      · rw [sigma3_other hd2 hl h0 hs1]; norm_num

private theorem sigma3_rel_minus (hd2 : 2 ≤ d) (j : Fin (d + 1)) :
    sigma3 d hd2 j ^ 3 + ω3 * sigma3 d hd2 j ^ 2 + ω3 ^ 2 * sigma3 d hd2 j =
      if j = 0 then 3 else 0 := by
  by_cases h0 : j = 0
  · subst h0; rw [sigma3_zero hd2, if_pos rfl]
    linear_combination 3 * ω3_cubed
  · rw [if_neg h0]
    by_cases hl : j = Fin.last d
    · subst hl; rw [sigma3_last hd2]
      linear_combination ω3_sq_add_ω3_add_one
    · by_cases hs1 : j = slot1 d hd2
      · subst hs1; rw [sigma3_slot1 hd2]
        linear_combination (ω3 ^ 3 + ω3 ^ 2 + ω3 + 1) * ω3_cubed + ω3_sq_add_ω3_add_one
      · rw [sigma3_other hd2 hl h0 hs1]; norm_num

omit [FiniteDimensional ℂ K] in
private theorem x3E_eq_Zop3 (hd2 : 2 ≤ d) (t : K →L[ℂ] K) (e : ℂ) (s : Fin (d + 1))
    (hrel : ∀ j, sigma3 d hd2 j ^ 3 + e * sigma3 d hd2 j ^ 2 + e ^ 2 * sigma3 d hd2 j =
      if j = s then 3 else 0) :
    x3E d t s = (1 / 3 : ℂ) • (Zop3 d hd2 t ^ 3 + e • (lift d t * Zop3 d hd2 t ^ 2) +
      (e ^ 2) • (lift d t ^ 2 * Zop3 d hd2 t)) := by
  have h1 : Zop3 d hd2 t ^ 3 + e • (lift d t * Zop3 d hd2 t ^ 2) +
      (e ^ 2) • (lift d t ^ 2 * Zop3 d hd2 t) = (3 : ℂ) • x3E d t s := by
    unfold lift Zop3 x3E
    rw [coord_pow, coord_pow, coord_pow, coord_mul, coord_mul, coord_smul, coord_smul,
      coord_add, coord_add, coord_smul]
    refine coord_congr fun j => ?_
    rw [_root_.smul_pow, _root_.smul_pow, mul_smul_comm, mul_smul_comm, smul_smul, smul_smul,
      ← pow_succ' t 2, ← pow_succ t 2, ← add_smul, ← add_smul, hrel j]
    split_ifs <;> simp
  rw [h1, smul_smul]
  norm_num

omit [FiniteDimensional ℂ K] in
private theorem norm_Wop3_sub_le (hd2 : 2 ≤ d) (t : K →L[ℂ] K) (ht : ‖t‖ ≤ 1)
    (u : Fin (d + 1) → ℂ) (hu0 : u 0 = ω3) (hu1 : u (slot1 d hd2) = ω3 ^ 2)
    (hul : u (Fin.last d) = 1) (τ : ℝ) (hτ1 : τ ≤ 1)
    (hu : ∀ j, j ≠ 0 → j ≠ slot1 d hd2 → j ≠ Fin.last d → ‖u j‖ ≤ τ)
    (η : ℂ) (hη : ‖η‖ ≤ τ) (S : Pw d K →L[ℂ] Pw d K) (hS : ‖S - lift d t‖ ≤ τ) (hS1 : ‖S‖ ≤ 1)
    (e : ℂ) (he : ‖e‖ = 1) (s : Fin (d + 1))
    (hrel : ∀ j, sigma3 d hd2 j ^ 3 + e * sigma3 d hd2 j ^ 2 + e ^ 2 * sigma3 d hd2 j =
      if j = s then 3 else 0) :
    ‖Wop3 (yOp t u η) S e - x3E d t s‖ ≤ 9 * τ := by
  have hτ : 0 ≤ τ := (norm_nonneg _).trans hη
  have hun : ∀ j, ‖u j‖ ≤ 1 := by
    intro j
    by_cases h0 : j = 0
    · rw [h0, hu0, norm_ω3]
    · by_cases hs1 : j = slot1 d hd2
      · rw [hs1, hu1, norm_ω3_sq]
      · by_cases hl : j = Fin.last d
        · rw [hl, hul, norm_one]
        · exact (hu j h0 hs1 hl).trans hτ1
  have hy := norm_yOp_le_two t ht u hun η (hη.trans hτ1)
  have hZ := norm_Zop3_le hd2 t ht
  have hx := (norm_lift_le (d := d) t).trans ht
  have hyZ := norm_y_sub_Zop3_le hd2 t ht u hu0 hu1 hul τ hu η hη
  have k0 := norm_cube_sub_cube_le (yOp t u η) (Zop3 d hd2 t) hy hZ hyZ
  have k1 := norm_Sy2_sub_xZ2_le (yOp t u η) (Zop3 d hd2 t) S (lift d t) hy hZ hS1 hyZ hS
  have k2 := norm_S2y_sub_x2Z_le (yOp t u η) (Zop3 d hd2 t) S (lift d t) hZ hS1 hx hyZ hS
  rw [x3E_eq_Zop3 hd2 t e s hrel, Wop3]
  have hid : (1 / 3 : ℂ) • (yOp t u η ^ 3 + e • (S * yOp t u η ^ 2) +
        (e ^ 2) • (S ^ 2 * yOp t u η)) -
      (1 / 3 : ℂ) • (Zop3 d hd2 t ^ 3 + e • (lift d t * Zop3 d hd2 t ^ 2) +
        (e ^ 2) • (lift d t ^ 2 * Zop3 d hd2 t)) =
      (1 / 3 : ℂ) • ((yOp t u η ^ 3 - Zop3 d hd2 t ^ 3) +
        e • (S * yOp t u η ^ 2 - lift d t * Zop3 d hd2 t ^ 2) +
        (e ^ 2) • (S ^ 2 * yOp t u η - lift d t ^ 2 * Zop3 d hd2 t)) := by
    simp only [smul_add, smul_sub]; abel
  rw [hid, norm_smul]
  have hn : ‖(1 / 3 : ℂ)‖ = 1 / 3 := by simp
  rw [hn]
  have he2 : ‖e ^ 2‖ = 1 := by rw [norm_pow, he, one_pow]
  have ha := norm_add_le
    ((yOp t u η ^ 3 - Zop3 d hd2 t ^ 3) + e • (S * yOp t u η ^ 2 - lift d t * Zop3 d hd2 t ^ 2))
    ((e ^ 2) • (S ^ 2 * yOp t u η - lift d t ^ 2 * Zop3 d hd2 t))
  have hb := norm_add_le (yOp t u η ^ 3 - Zop3 d hd2 t ^ 3)
    (e • (S * yOp t u η ^ 2 - lift d t * Zop3 d hd2 t ^ 2))
  rw [norm_smul, he, one_mul] at hb
  rw [norm_smul, he2, one_mul] at ha
  linarith

end SplitK3

/-! ## Assembled 2-root and 3-root coupled-block inductive steps -/

private theorem step_eps_real {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (R : E →L[ℂ] E)
    {σ b : ℝ} (hσ : 0 < σ) (hb : 0 < b) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ b ∧ ‖(ε : ℂ) • R‖ ≤ σ := by
  have hR : 0 < ‖R‖ + 1 := by positivity
  have he1 : 0 < σ / (‖R‖ + 1) := div_pos hσ hR
  set ε : ℝ := min b (σ / (‖R‖ + 1))
  have hε0 : 0 < ε := lt_min hb he1
  refine ⟨ε, hε0, min_le_left _ _, ?_⟩
  refine (ContinuousLinearMap.opNorm_smul_le _ R).trans ?_
  rw [Complex.norm_real, Real.norm_of_nonneg hε0.le]
  have hle : ε ≤ σ / (‖R‖ + 1) := min_le_right _ _
  have := mul_le_mul_of_nonneg_right hle (norm_nonneg R)
  rw [div_mul_eq_mul_div] at this
  refine this.trans ?_
  rw [div_le_iff₀ hR]
  nlinarith [norm_nonneg R]

/-- **2-root coupled-block step in `I1K 3`** with slot divisibility `M ∣ (d + 1)`, decoupled
post-dimension `ε ≤ ε_bound d`, power decay `‖S ^ q‖ ≤ 2 * ε`, and quadratic boundary persistence
`‖(ε⁻² • S ^ (2 * q)) (Vmap v) - Vmap (t ^ 2 v)‖ ≤ 6 * τ * ‖v‖`. -/
theorem step_two_root {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [FiniteDimensional ℂ K] (t : K →L[ℂ] K) (q M : ℕ) (ht : IsBlock t q) (hq : 1 ≤ q)
    (hM : 1 ≤ M) (τ : ℝ) (hτ : 0 < τ) (hn : ‖t‖ + τ ≤ 1)
    (ε_bound : ℕ → ℝ) (hεb : ∀ d, 0 < ε_bound d) :
    ∃ d : ℕ, 2 ≤ d ∧ M ∣ (d + 1) ∧ ∃ (S : Pw d K →L[ℂ] Pw d K) (μ ε : ℝ),
      0 < μ ∧ 0 < ε ∧ ε ≤ ε_bound d ∧
      IsBlock S (q * (d + 1)) ∧
      ‖S - lift d t‖ ≤ τ ∧ ‖S‖ ≤ 1 ∧
      ‖S ^ q‖ ≤ 2 * ε ∧
      ‖(((ε ^ 2)⁻¹ : ℝ) : ℂ) • (S ^ (2 * q))‖ ≤ 4 ∧
      (∀ v : K,
        ‖((((ε ^ 2)⁻¹ : ℝ) : ℂ) • (S ^ (2 * q))) (Vmap d K v) - Vmap d K ((t ^ 2) v)‖
          ≤ 6 * τ * ‖v‖) ∧
      (∀ v w : Pw d K, ‖v‖ ≤ 2 → ‖w‖ ≤ 2 → 1 / 2 ≤ ‖Vminus d K v‖ → 1 / 2 ≤ ‖Vplus d K w‖ →
        ∃ A ∈ I1K 3 S, μ ≤ (⟪w, A v⟫_ℂ).re) ∧
      (∀ Ap Am : K →L[ℂ] K, Ap ∈ I1K 3 t → Am ∈ I1K 3 t →
        ∃ G ∈ I1K 3 S, ‖G - sepOp d Ap Am‖ ≤ 40 * LconstK 3 t * τ) := by
  have ht1 : ‖t‖ ≤ 1 := by linarith [norm_nonneg t]
  have hτ1 : τ ≤ 1 := by linarith [norm_nonneg t]
  obtain ⟨d, hd, hdvd, u, hu0, hul, hur, hu⟩ := exists_multipliers_two q M hM τ hτ
  have hd2 : 2 ≤ d := by omega
  have hd1 : 1 ≤ d := by omega
  have hη0 : ((τ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hτ.ne'
  have hη : ‖((τ : ℝ) : ℂ)‖ ≤ τ := by rw [Complex.norm_real, Real.norm_of_nonneg hτ.le]
  obtain ⟨R, hR⟩ := exists_S t q ht hq u hu (τ : ℂ) hη0
  obtain ⟨ε, hε0, hεb', hε⟩ := step_eps_real R hτ (hεb d)
  have hεC0 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε0.ne'
  obtain ⟨hblock, hpow⟩ := hR (ε : ℂ) hεC0
  set S := lift d t + (ε : ℂ) • R with hSdef
  have ha : ‖S - lift d t‖ ≤ τ := by rw [hSdef, add_sub_cancel_left]; exact hε
  have hS1 : ‖S‖ ≤ 1 := by
    have := norm_le_norm_add_norm_sub' S (lift d t)
    have := norm_lift_le (d := d) t
    linarith
  have hu1 : ∀ j, ‖u j‖ ≤ 1 := by
    intro j
    by_cases h0 : j = 0
    · rw [h0, hu0]; simp
    · by_cases hl : j = Fin.last d
      · rw [hl, hul]; simp
      · exact (hur j h0 hl).trans hτ1
  have hy2 : ‖yOp t u (τ : ℂ)‖ ≤ 2 := norm_yOp_le_two t ht1 u hu1 (τ : ℂ) (hη.trans hτ1)
  have hSq : ‖S ^ q‖ ≤ 2 * ε := by
    rw [hpow, norm_smul, Complex.norm_real, Real.norm_of_nonneg hε0.le]
    nlinarith
  have hS2q_eq : (((ε ^ 2)⁻¹ : ℝ) : ℂ) • (S ^ (2 * q)) = yOp t u (τ : ℂ) ^ 2 := by
    rw [mul_comm 2 q, pow_mul, hpow, _root_.smul_pow, smul_smul, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, inv_mul_cancel₀ (pow_ne_zero 2 hε0.ne'), Complex.ofReal_one, one_smul]
  have hS2q_norm : ‖(((ε ^ 2)⁻¹ : ℝ) : ℂ) • (S ^ (2 * q))‖ ≤ 4 := by
    rw [hS2q_eq, sq]
    exact (norm_mul_le_of_le hy2 hy2).trans (by norm_num)
  have hS2q_Vmap : ∀ v : K,
      ‖((((ε ^ 2)⁻¹ : ℝ) : ℂ) • (S ^ (2 * q))) (Vmap d K v) - Vmap d K ((t ^ 2) v)‖
        ≤ 6 * τ * ‖v‖ := by
    intro v
    rw [hS2q_eq, ← Zop2_sq_Vmap hd1, ← _root_.sub_apply]
    have hsq := norm_sq_sub_sq_le (yOp t u (τ : ℂ)) (Zop2 d t) hy2 (norm_Zop2_le t ht1)
      (norm_y_sub_Zop2_le hd1 t ht1 u hu0 hul τ hur (τ : ℂ) hη)
    refine ((yOp t u (τ : ℂ) ^ 2 - Zop2 d t ^ 2).le_opNorm _).trans ?_
    rw [norm_Vmap hd1]
    exact mul_le_mul_of_nonneg_right hsq (norm_nonneg v)
  have hqual : ∀ ξ ζ : Pw d K, Vminus d K ξ ≠ 0 → Vplus d K ζ ≠ 0 →
      ∃ A ∈ AlgK 3 S, ⟪ζ, A ξ⟫_ℂ ≠ 0 := by
    intro ξ ζ hξ hζ
    refine qual_reachK3 t q ht.pow_eq_zero hq hd u (τ : ℂ) (ε : ℂ) S hblock hpow ξ ζ ?_ ?_
    · intro h; exact hξ (by rw [Vminus_apply, h, smul_zero])
    · intro h; exact hζ (by rw [Vplus_apply, h, smul_zero])
  obtain ⟨μ, hμ, hreach⟩ := reach_of_qualK 3 S (Vminus d K) (Vplus d K) hqual
  have hrel_p : ∀ j, sigma2 d j ^ 2 + 1 * sigma2 d j = if j = Fin.last d then 2 else 0 := by
    intro j
    by_cases hl : j = Fin.last d
    · subst hl; rw [sigma2_last, if_pos rfl]; norm_num
    · by_cases h0 : j = 0
      · subst h0; rw [sigma2_zero hd1, if_neg hl]; norm_num
      · rw [sigma2_other hl h0, if_neg hl]; norm_num
  have hrel_m : ∀ j, sigma2 d j ^ 2 + (-1) * sigma2 d j = if j = 0 then 2 else 0 := by
    intro j
    by_cases hl : j = Fin.last d
    · subst hl; rw [sigma2_last, if_neg (zero_ne_last hd1).symm]; norm_num
    · by_cases h0 : j = 0
      · subst h0; rw [sigma2_zero hd1, if_pos rfl]; norm_num
      · rw [sigma2_other hl h0, if_neg h0]; norm_num
  refine ⟨d, hd2, hdvd, S, μ, ε, hμ, hε0, hεb', hblock, ha, hS1, hSq, hS2q_norm, hS2q_Vmap,
    hreach, fun Ap Am hAp hAm => ?_⟩
  exact finish_split_K3 hd1 t ht1 τ hτ.le S (Wop2 (yOp t u (τ : ℂ)) S 1)
    (Wop2 (yOp t u (τ : ℂ)) S (-1)) ha hS1 (Wop2_mem hq hεC0 hpow 1)
    (Wop2_mem hq hεC0 hpow (-1))
    (norm_Wop2_sub_le hd1 t ht1 u hu0 hul τ hτ1 hur (τ : ℂ) hη S ha hS1 1 (by simp) _ hrel_p)
    (norm_Wop2_sub_le hd1 t ht1 u hu0 hul τ hτ1 hur (τ : ℂ) hη S ha hS1 (-1) (by simp) _ hrel_m)
    (LconstK 3 t) (LconstK_spec 3 t) Ap Am hAp hAm

/-- **3-root DFT coupled-block step in `I1K 3`** with slot divisibility `M ∣ (d + 1)`, decoupled
post-dimension `ε ≤ ε_bound d`, power decay `‖S ^ q‖ ≤ 2 * ε`, and cubic boundary persistence
`‖(ε⁻³ • S ^ (3 * q)) (Vmap v) - Vmap (t ^ 3 v)‖ ≤ 14 * τ * ‖v‖`. -/
theorem step_three_root {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [FiniteDimensional ℂ K] (t : K →L[ℂ] K) (q M : ℕ) (ht : IsBlock t q) (hq : 1 ≤ q)
    (hM : 1 ≤ M) (τ : ℝ) (hτ : 0 < τ) (hn : ‖t‖ + τ ≤ 1)
    (ε_bound : ℕ → ℝ) (hεb : ∀ d, 0 < ε_bound d) :
    ∃ d : ℕ, 2 ≤ d ∧ M ∣ (d + 1) ∧ ∃ (S : Pw d K →L[ℂ] Pw d K) (μ ε : ℝ),
      0 < μ ∧ 0 < ε ∧ ε ≤ ε_bound d ∧
      IsBlock S (q * (d + 1)) ∧
      ‖S - lift d t‖ ≤ τ ∧ ‖S‖ ≤ 1 ∧
      ‖S ^ q‖ ≤ 2 * ε ∧
      ‖(((ε ^ 3)⁻¹ : ℝ) : ℂ) • (S ^ (3 * q))‖ ≤ 8 ∧
      (∀ v : K,
        ‖((((ε ^ 3)⁻¹ : ℝ) : ℂ) • (S ^ (3 * q))) (Vmap d K v) - Vmap d K ((t ^ 3) v)‖
          ≤ 14 * τ * ‖v‖) ∧
      (∀ v w : Pw d K, ‖v‖ ≤ 2 → ‖w‖ ≤ 2 → 1 / 2 ≤ ‖Vminus d K v‖ → 1 / 2 ≤ ‖Vplus d K w‖ →
        ∃ A ∈ I1K 3 S, μ ≤ (⟪w, A v⟫_ℂ).re) ∧
      (∀ Ap Am : K →L[ℂ] K, Ap ∈ I1K 3 t → Am ∈ I1K 3 t →
        ∃ G ∈ I1K 3 S, ‖G - sepOp d Ap Am‖ ≤ 40 * LconstK 3 t * τ) := by
  have ht1 : ‖t‖ ≤ 1 := by linarith [norm_nonneg t]
  have hτ1 : τ ≤ 1 := by linarith [norm_nonneg t]
  obtain ⟨d, hd, hdvd, hd2, u, hu0, hu1, hul, hur, hu⟩ := exists_multipliers_three q M hM τ hτ
  change u (slot1 d hd2) = ω3 ^ 2 at hu1
  change ∀ t, t ≠ 0 → t ≠ slot1 d hd2 → t ≠ Fin.last d → ‖u t‖ ≤ τ at hur
  have hd1 : 1 ≤ d := by omega
  have hη0 : ((τ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hτ.ne'
  have hη : ‖((τ : ℝ) : ℂ)‖ ≤ τ := by rw [Complex.norm_real, Real.norm_of_nonneg hτ.le]
  obtain ⟨R, hR⟩ := exists_S t q ht hq u hu (τ : ℂ) hη0
  obtain ⟨ε, hε0, hεb', hε⟩ := step_eps_real R hτ (hεb d)
  have hεC0 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε0.ne'
  obtain ⟨hblock, hpow⟩ := hR (ε : ℂ) hεC0
  set S := lift d t + (ε : ℂ) • R with hSdef
  have ha : ‖S - lift d t‖ ≤ τ := by rw [hSdef, add_sub_cancel_left]; exact hε
  have hS1 : ‖S‖ ≤ 1 := by
    have := norm_le_norm_add_norm_sub' S (lift d t)
    have := norm_lift_le (d := d) t
    linarith
  have hun : ∀ j, ‖u j‖ ≤ 1 := by
    intro j
    by_cases h0 : j = 0
    · rw [h0, hu0, norm_ω3]
    · by_cases hs1 : j = slot1 d hd2
      · rw [hs1, hu1, norm_ω3_sq]
      · by_cases hl : j = Fin.last d
        · rw [hl, hul, norm_one]
        · exact (hur j h0 hs1 hl).trans hτ1
  have hy2 : ‖yOp t u (τ : ℂ)‖ ≤ 2 := norm_yOp_le_two t ht1 u hun (τ : ℂ) (hη.trans hτ1)
  have hSq : ‖S ^ q‖ ≤ 2 * ε := by
    rw [hpow, norm_smul, Complex.norm_real, Real.norm_of_nonneg hε0.le]
    nlinarith
  have hS3q_eq : (((ε ^ 3)⁻¹ : ℝ) : ℂ) • (S ^ (3 * q)) = yOp t u (τ : ℂ) ^ 3 := by
    rw [mul_comm 3 q, pow_mul, hpow, _root_.smul_pow, smul_smul, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, inv_mul_cancel₀ (pow_ne_zero 3 hε0.ne'), Complex.ofReal_one, one_smul]
  have hS3q_norm : ‖(((ε ^ 3)⁻¹ : ℝ) : ℂ) • (S ^ (3 * q))‖ ≤ 8 := by
    rw [hS3q_eq, pow_succ, sq]
    have h4 := norm_mul_le_of_le hy2 hy2
    exact (norm_mul_le_of_le h4 hy2).trans (by norm_num)
  have hS3q_Vmap : ∀ v : K,
      ‖((((ε ^ 3)⁻¹ : ℝ) : ℂ) • (S ^ (3 * q))) (Vmap d K v) - Vmap d K ((t ^ 3) v)‖
        ≤ 14 * τ * ‖v‖ := by
    intro v
    rw [hS3q_eq, ← Zop3_cubed_Vmap hd2, ← _root_.sub_apply]
    have hcb := norm_cube_sub_cube_le (yOp t u (τ : ℂ)) (Zop3 d hd2 t) hy2 (norm_Zop3_le hd2 t ht1)
      (norm_y_sub_Zop3_le hd2 t ht1 u hu0 hu1 hul τ hur (τ : ℂ) hη)
    refine ((yOp t u (τ : ℂ) ^ 3 - Zop3 d hd2 t ^ 3).le_opNorm _).trans ?_
    rw [norm_Vmap hd1]
    exact mul_le_mul_of_nonneg_right hcb (norm_nonneg v)
  have hqual : ∀ ξ ζ : Pw d K, Vminus d K ξ ≠ 0 → Vplus d K ζ ≠ 0 →
      ∃ A ∈ AlgK 3 S, ⟪ζ, A ξ⟫_ℂ ≠ 0 := by
    intro ξ ζ hξ hζ
    refine qual_reachK3 t q ht.pow_eq_zero hq hd u (τ : ℂ) (ε : ℂ) S hblock hpow ξ ζ ?_ ?_
    · intro h; exact hξ (by rw [Vminus_apply, h, smul_zero])
    · intro h; exact hζ (by rw [Vplus_apply, h, smul_zero])
  obtain ⟨μ, hμ, hreach⟩ := reach_of_qualK 3 S (Vminus d K) (Vplus d K) hqual
  refine ⟨d, hd2, hdvd, S, μ, ε, hμ, hε0, hεb', hblock, ha, hS1, hSq, hS3q_norm, hS3q_Vmap,
    hreach, fun Ap Am hAp hAm => ?_⟩
  exact finish_split_K3 hd1 t ht1 τ hτ.le S (Wop3 (yOp t u (τ : ℂ)) S 1)
    (Wop3 (yOp t u (τ : ℂ)) S ω3) ha hS1 (Wop3_mem hq hεC0 hpow 1)
    (Wop3_mem hq hεC0 hpow ω3)
    (norm_Wop3_sub_le hd2 t ht1 u hu0 hu1 hul τ hτ1 hur (τ : ℂ) hη S ha hS1 1 (by simp) _
      (sigma3_rel_plus hd2))
    (norm_Wop3_sub_le hd2 t ht1 u hu0 hu1 hul τ hτ1 hur (τ : ℂ) hη S ha hS1 ω3 norm_ω3 _
      (sigma3_rel_minus hd2))
    (LconstK 3 t) (LconstK_spec 3 t) Ap Am hAp hAm

end TruthMines.Core.OperatorTheory.CoupledBlocks
