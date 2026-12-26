/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FrobeniusJordanCrossingWires.Statement
import TruthMines.Results.FrobeniusJordanCrossingWires.FrobeniusJordanFiltration
import TruthMines.Results.FrobeniusJordanCrossingWires.GridRectangleDecoupling
import TruthMines.Results.FrobeniusJordanCrossingWires.PermutationConcentration
import TruthMines.Results.FrobeniusJordanCrossingWires.RowBucketCompression
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Proof of Sharpened Mod-`2` Clique Compression Beyond `19 / 20` (`Claim 2`)

Combines:
1. the exact `ε`-free Crossing-Wire Lemma
   `HasCrossingWireSplit w ⌈(4 - (3 / 2) log₂ 3) w⌉₊` from `FrobeniusJordanFiltration.lean`,
2. grid rectangle decoupling and transpose duality from `GridRectangleDecoupling.lean`,
3. finite random-permutation bucket-pair concentration from `PermutationConcentration.lean`, and
4. zero-padded row-bucket mod-`2` clique compression from `RowBucketCompression.lean`

to prove `Claim.sharpenedCliqueCompressionBeyondNineteenTwentieths` for every rational compression
ratio `p / q ∈ ((12 - 3 log₂ 3) / 8, 1)`.
-/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.FrobeniusJordanCrossingWires

open scoped BigOperators

/-! ## Logarithmic Bounds on the Crossing-Wire Cut Width -/

private noncomputable def crossingCutWidth (w : ℕ) : ℕ :=
  ⌈(4 - (3 / 2 : ℝ) * Real.logb 2 3) * (w : ℝ)⌉₊

private lemma four_thirds_lt_logb_two_three : (4 : ℝ) / 3 < Real.logb 2 3 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow : ((2 : ℝ) ^ 4) < (3 : ℝ) ^ 3 := by norm_num
  have hlt := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlt
  push_cast at hlt
  unfold Real.logb
  rw [lt_div_iff₀ hlog2]
  linarith

private lemma logb_two_three_lt_two : Real.logb 2 3 < 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow : (3 : ℝ) < (2 : ℝ) ^ 2 := by norm_num
  have hlt := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow] at hlt
  push_cast at hlt
  unfold Real.logb
  rw [div_lt_iff₀ hlog2]
  linarith

private lemma crossingCutWidth_le_two_mul {w : ℕ} (hw1 : 1 ≤ w) :
    crossingCutWidth w ≤ 2 * w := by
  unfold crossingCutWidth
  refine Nat.ceil_le.mpr ?_
  push_cast
  have h43 := four_thirds_lt_logb_two_three
  have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
  nlinarith

private lemma crossingCutWidth_lt_add_one (w : ℕ) :
    (crossingCutWidth w : ℝ) < (4 - (3 / 2 : ℝ) * Real.logb 2 3) * (w : ℝ) + 1 := by
  unfold crossingCutWidth
  have hlt2 := logb_two_three_lt_two
  have hw_nn : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
  have hnn : 0 ≤ (4 - (3 / 2 : ℝ) * Real.logb 2 3) * (w : ℝ) := by nlinarith
  exact Nat.ceil_lt_add_one hnn

/-! ## Row-Cost Kernel Bounds and Mean Inequality for Row-Heavy `χ` -/

private lemma rowCostKernel_diag {g : ℕ} (L_w w : ℕ) (χ : RectChoice g) (r : Fin g) :
    rowCostKernel L_w w χ r r = 0 := by
  unfold rowCostKernel
  simp

private lemma rowCostKernel_nonneg {g : ℕ} (L_w w : ℕ) (χ : RectChoice g) (r₁ r₂ : Fin g) :
    0 ≤ rowCostKernel L_w w χ r₁ r₂ := by
  unfold rowCostKernel
  split_ifs
  · norm_num
  · positivity

private lemma rowCostKernel_le_H {g : ℕ} (hg1 : 1 ≤ g) {L_w w : ℕ} (hLw : L_w ≤ 2 * w)
    (χ : RectChoice g) (r₁ r₂ : Fin g) :
    rowCostKernel L_w w χ r₁ r₂ ≤ (g : ℝ) ^ 2 * (w : ℝ) := by
  unfold rowCostKernel
  by_cases h : r₁ = r₂
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    positivity
  · rw [dite_eq_right_of_eq_false (eq_false h)]
    have hnat :
        g * w + ∑ e_c : CliqueEdge g,
            (if χ (mkCliqueEdge r₁ r₂ h, e_c) = false then L_w else 2 * w) ≤
          g ^ 2 * w := by
      have hsum_le :
          (∑ e_c : CliqueEdge g,
            (if χ (mkCliqueEdge r₁ r₂ h, e_c) = false then L_w else 2 * w)) ≤
          Fintype.card (CliqueEdge g) * (2 * w) := by
        calc
          (∑ e_c : CliqueEdge g,
              (if χ (mkCliqueEdge r₁ r₂ h, e_c) = false then L_w else 2 * w))
              ≤ ∑ _e_c : CliqueEdge g, (2 * w) := by
                refine Finset.sum_le_sum fun e_c _ => ?_
                split_ifs <;> omega
          _ = Fintype.card (CliqueEdge g) * (2 * w) := by
                rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      have hcard := two_mul_card_cliqueEdge g
      have hmul : Fintype.card (CliqueEdge g) * (2 * w) = g * (g - 1) * w := by
        calc
          Fintype.card (CliqueEdge g) * (2 * w)
              = (2 * Fintype.card (CliqueEdge g)) * w := by ring
          _ = g * (g - 1) * w := by rw [hcard]
      have hid : g * w + g * (g - 1) * w = g ^ 2 * w := by
        zify [hg1]
        ring
      omega
    have hreal : ((g * w + ∑ e_c : CliqueEdge g,
        (if χ (mkCliqueEdge r₁ r₂ h, e_c) = false then L_w else 2 * w) : ℕ) : ℝ) ≤
        ((g ^ 2 * w : ℕ) : ℝ) := by
      exact_mod_cast hnat
    simpa using hreal

private lemma rowCostKernel_offDiag_mean_le {g : ℕ} (hg2 : 2 ≤ g)
    {L_w w : ℕ} (hLw : L_w ≤ 2 * w) (χ : RectChoice g)
    (hheavy : Fintype.card (CliqueEdge g × CliqueEdge g) ≤
      2 * ((Finset.univ : Finset (CliqueEdge g × CliqueEdge g)).filter
        (fun rect => χ rect = false)).card) :
    (∑ r₁ : Fin g, ∑ r₂ : Fin g, rowCostKernel L_w w χ r₁ r₂) /
        ((g : ℝ) * ((g : ℝ) - 1)) ≤
      (g : ℝ) * (w : ℝ) + (g : ℝ) ^ 2 * ((L_w : ℝ) + 2 * (w : ℝ)) / 4 := by
  let OffSet : Finset (Fin g × Fin g) := Finset.univ.filter (fun p => p.1 ≠ p.2)
  let Off := {p : Fin g × Fin g // p ∈ OffSet}
  have hsum_off :
      (∑ r₁ : Fin g, ∑ r₂ : Fin g, rowCostKernel L_w w χ r₁ r₂) =
        ∑ p : Off, rowCostKernel L_w w χ p.1.1 p.1.2 := by
    rw [← Fintype.sum_prod_type']
    have hsplit := (Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset (Fin g × Fin g)) (fun p => p.1 ≠ p.2)
      (fun p => rowCostKernel L_w w χ p.1 p.2)).symm
    rw [hsplit]
    have hzero :
        (∑ p ∈ (Finset.univ : Finset (Fin g × Fin g)).filter (fun p => ¬ (p.1 ≠ p.2)),
          rowCostKernel L_w w χ p.1 p.2) = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      have heq : p.1 = p.2 := Classical.not_not.mp (Finset.mem_filter.mp hp).2
      rw [heq, rowCostKernel_diag]
    rw [hzero, add_zero]
    exact (Finset.sum_coe_sort OffSet
      (fun p : Fin g × Fin g => rowCostKernel L_w w χ p.1 p.2)).symm
  let eOff : CliqueEdge g × Bool ≃ Off :=
    { toFun := fun ⟨edge, dir⟩ =>
        if dir = false then
          ⟨(edge.1.1, edge.1.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_lt edge.2⟩⟩
        else
          ⟨(edge.1.2, edge.1.1),
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ne_of_lt edge.2).symm⟩⟩
      invFun := fun ⟨p, hp⟩ =>
        (mkCliqueEdge p.1 p.2 (Finset.mem_filter.mp hp).2, decide (p.2 < p.1))
      left_inv := fun ⟨edge, dir⟩ => by
        cases dir
        · dsimp
          have hn : ¬ (edge.1.2 < edge.1.1) := not_lt.mpr (le_of_lt edge.2)
          rw [mkCliqueEdge_self, decide_eq_false hn]
        · dsimp
          rw [mkCliqueEdge_symm, mkCliqueEdge_self, decide_eq_true edge.2]
      right_inv := fun ⟨⟨u, v⟩, hp⟩ => by
        apply Subtype.ext
        dsimp only
        rcases lt_or_gt_of_ne (Finset.mem_filter.mp hp).2 with hlt | hgt
        · have hn : ¬ (v < u) := not_lt.mpr (le_of_lt hlt)
          simp [hn, mkCliqueEdge_of_lt hlt]
        · simp [hgt, mkCliqueEdge_of_gt hgt] }
  have hsum_dir :
      (∑ p : Off, rowCostKernel L_w w χ p.1.1 p.1.2) =
        ((2 * Fintype.card (CliqueEdge g) * (g * w) +
          2 * ∑ rect : CliqueEdge g × CliqueEdge g,
            (if χ rect = false then L_w else 2 * w) : ℕ) : ℝ) := by
    rw [← Equiv.sum_comp eOff, Fintype.sum_prod_type]
    have hpair : ∀ e_r : CliqueEdge g,
        (∑ dir : Bool, rowCostKernel L_w w χ (eOff (e_r, dir)).1.1 (eOff (e_r, dir)).1.2) =
          2 * ((g * w + ∑ e_c : CliqueEdge g,
            (if χ (e_r, e_c) = false then L_w else 2 * w) : ℕ) : ℝ) := by
      intro e_r
      rw [Fintype.sum_bool]
      have hf : rowCostKernel L_w w χ (eOff (e_r, false)).1.1 (eOff (e_r, false)).1.2 =
          ((g * w + ∑ e_c : CliqueEdge g,
            (if χ (e_r, e_c) = false then L_w else 2 * w) : ℕ) : ℝ) := by
        dsimp [eOff]
        unfold rowCostKernel
        rw [dite_eq_right_of_eq_false (eq_false (ne_of_lt e_r.2))]
        simp_rw [mkCliqueEdge_self e_r]
      have ht : rowCostKernel L_w w χ (eOff (e_r, true)).1.1 (eOff (e_r, true)).1.2 =
          ((g * w + ∑ e_c : CliqueEdge g,
            (if χ (e_r, e_c) = false then L_w else 2 * w) : ℕ) : ℝ) := by
        dsimp [eOff]
        unfold rowCostKernel
        rw [dite_eq_right_of_eq_false (eq_false (ne_of_lt e_r.2).symm)]
        simp_rw [mkCliqueEdge_symm e_r.1.2 e_r.1.1 _, mkCliqueEdge_self e_r]
      rw [ht, hf]
      ring
    simp_rw [hpair, ← Finset.mul_sum]
    push_cast
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Fintype.sum_prod_type']
    ring
  let F₀ := (Finset.univ : Finset (CliqueEdge g × CliqueEdge g)).filter
    (fun rect => χ rect = false)
  let R := Fintype.card (CliqueEdge g × CliqueEdge g)
  have hrect_le :
      2 * (∑ rect : CliqueEdge g × CliqueEdge g, (if χ rect = false then L_w else 2 * w)) ≤
        R * (L_w + 2 * w) := by
    have hpart :
        (∑ rect : CliqueEdge g × CliqueEdge g, (if χ rect = false then L_w else 2 * w)) =
          F₀.card * L_w + (R - F₀.card) * (2 * w) := by
      have hsp := (Finset.sum_filter_add_sum_filter_not
        (Finset.univ : Finset (CliqueEdge g × CliqueEdge g))
        (fun rect => χ rect = false)
        (fun rect => if χ rect = false then L_w else 2 * w)).symm
      rw [hsp]
      have h1 : (∑ rect ∈ F₀, (if χ rect = false then L_w else 2 * w)) = F₀.card * L_w := by
        trans (∑ _rect ∈ F₀, L_w)
        · refine Finset.sum_congr rfl fun rect hr => ?_
          have h := (Finset.mem_filter.mp hr).2
          simp [h]
        · rw [Finset.sum_const, smul_eq_mul]
      have h2 :
          (∑ rect ∈ Finset.univ.filter (fun rect : CliqueEdge g × CliqueEdge g =>
              ¬ (χ rect = false)),
            (if χ rect = false then L_w else 2 * w)) =
          (R - F₀.card) * (2 * w) := by
        have hc :
            (Finset.univ.filter (fun rect : CliqueEdge g × CliqueEdge g =>
              ¬ (χ rect = false))).card = R - F₀.card := by
          have hu : F₀.card +
              (Finset.univ.filter (fun rect : CliqueEdge g × CliqueEdge g =>
                ¬ (χ rect = false))).card = R := by
            have := Finset.card_filter_add_card_filter_not
              (s := (Finset.univ : Finset (CliqueEdge g × CliqueEdge g)))
              (p := fun rect => χ rect = false)
            simpa [F₀, R] using this
          omega
        trans (∑ _rect ∈ Finset.univ.filter (fun rect : CliqueEdge g × CliqueEdge g =>
            ¬ (χ rect = false)), (2 * w))
        · refine Finset.sum_congr rfl fun rect hr => ?_
          have h := (Finset.mem_filter.mp hr).2
          simp [h]
        · rw [Finset.sum_const, smul_eq_mul, hc]
      exact congrArg₂ (· + ·) h1 h2
    rw [hpart]
    have hF_le : F₀.card ≤ R := by
      dsimp [R]; rw [← Finset.card_univ]; exact Finset.card_le_card (Finset.subset_univ _)
    have hR_le : R ≤ 2 * F₀.card := hheavy
    zify [hLw, hF_le] at hR_le ⊢
    nlinarith
  have h4R : 4 * R = (g * (g - 1)) ^ 2 := by
    dsimp [R]
    rw [Fintype.card_prod]
    have hc := two_mul_card_cliqueEdge g
    calc
      4 * (Fintype.card (CliqueEdge g) * Fintype.card (CliqueEdge g))
          = (2 * Fintype.card (CliqueEdge g)) ^ 2 := by ring
      _ = (g * (g - 1)) ^ 2 := by rw [hc]
  have h4sum :
      4 * (2 * Fintype.card (CliqueEdge g) * (g * w) +
          2 * ∑ rect : CliqueEdge g × CliqueEdge g,
            (if χ rect = false then L_w else 2 * w)) ≤
        (g * (g - 1)) * (4 * g * w + g ^ 2 * (L_w + 2 * w)) := by
    have hc := two_mul_card_cliqueEdge g
    have hle1 : g * (g - 1) ≤ g ^ 2 := by
      calc
        g * (g - 1) ≤ g * g := Nat.mul_le_mul_left g (Nat.sub_le g 1)
        _ = g ^ 2 := (sq g).symm
    calc
      4 * (2 * Fintype.card (CliqueEdge g) * (g * w) +
          2 * ∑ rect : CliqueEdge g × CliqueEdge g,
            (if χ rect = false then L_w else 2 * w))
          = 4 * (g * (g - 1)) * (g * w) +
              4 * (2 * ∑ rect : CliqueEdge g × CliqueEdge g,
                (if χ rect = false then L_w else 2 * w)) := by
            rw [hc]; ring
      _ ≤ 4 * (g * (g - 1)) * (g * w) + 4 * (R * (L_w + 2 * w)) :=
            Nat.add_le_add_left (Nat.mul_le_mul_left 4 hrect_le) _
      _ = 4 * (g * (g - 1)) * (g * w) + (4 * R) * (L_w + 2 * w) := by ring
      _ = 4 * (g * (g - 1)) * (g * w) + (g * (g - 1)) ^ 2 * (L_w + 2 * w) := by rw [h4R]
      _ = (g * (g - 1)) * (4 * g * w + (g * (g - 1)) * (L_w + 2 * w)) := by ring
      _ ≤ (g * (g - 1)) * (4 * g * w + g ^ 2 * (L_w + 2 * w)) :=
            Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ hle1) _)
  rw [hsum_off, hsum_dir]
  have hg1 : 1 ≤ g := by omega
  have hgg_pos : (0 : ℝ) < (g : ℝ) * ((g : ℝ) - 1) := by
    have : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg2
    nlinarith
  have h4real :
      4 * ((2 * Fintype.card (CliqueEdge g) * (g * w) +
          2 * ∑ rect : CliqueEdge g × CliqueEdge g,
            (if χ rect = false then L_w else 2 * w) : ℕ) : ℝ) ≤
        ((g : ℝ) * ((g : ℝ) - 1)) *
          (4 * (g : ℝ) * (w : ℝ) + (g : ℝ) ^ 2 * ((L_w : ℝ) + 2 * (w : ℝ))) := by
    have hcast :
        ((4 * (2 * Fintype.card (CliqueEdge g) * (g * w) +
          2 * ∑ rect : CliqueEdge g × CliqueEdge g,
            (if χ rect = false then L_w else 2 * w)) : ℕ) : ℝ) ≤
        (((g * (g - 1)) * (4 * g * w + g ^ 2 * (L_w + 2 * w)) : ℕ) : ℝ) := by
      exact_mod_cast h4sum
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_sub hg1, Nat.cast_one,
      Nat.cast_ofNat] at hcast ⊢
    linarith
  rw [div_le_iff₀ hgg_pos]
  linarith

/-! ## Parameterized Compression Assembly (Opaque Parameters for Fast `whnf`) -/

private lemma exists_clique_compression_of_bounds
    {k b g N w w' L_w : ℕ} {ρ δ : ℝ}
    (hk2 : 2 ≤ k) (hb1 : 1 ≤ b) (hw1 : 1 ≤ w)
    (hg : g = k * b) (hN : N = g ^ 2)
    (hLw_le : L_w ≤ 2 * w)
    (hLw_real : (L_w : ℝ) < (4 - (3 / 2 : ℝ) * Real.logb 2 3) * (w : ℝ) + 1)
    (hsplit_all : HasCrossingWireSplit w L_w)
    (hδ_pos : 0 < δ)
    (hα : (12 - 3 * Real.logb 2 3) / 8 = ρ - 4 * δ)
    (h1g : 1 / (g : ℝ) ≤ δ)
    (h1w : 1 / (4 * (w : ℝ)) ≤ δ)
    (hclog_le : 8 * (Nat.clog 2 k : ℝ) ≤ δ ^ 2 * (b : ℝ))
    (hw'_real : (w' : ℝ) = ρ * (b : ℝ) ^ 2 * ((g : ℝ) ^ 2 * (w : ℝ))) :
    ∃ (owner : RectChoice g → Fin N → Fin k)
      (compress : PartyClique N w → RectChoice g → PartyClique k w'),
      (∀ χ : RectChoice g, IsBalancedPartition (k * b ^ 2) (owner χ)) ∧
      (∀ K : PartyClique N w,
        K.value = ∑ χ : RectChoice g, (compress K χ).value) ∧
      (∀ (χ : RectChoice g) (s : Fin k) (K₁ K₂ : PartyClique N w),
        (∀ o : Fin N, owner χ o = s → K₁.siteFn o = K₂.siteFn o) →
        (compress K₁ χ).siteFn s = (compress K₂ χ).siteFn s) := by
  have hg2 : 2 ≤ g := by rw [hg]; nlinarith
  rcases hsplit_all with ⟨A, C, hRA, hCC, hsplit⟩
  rcases hRA with ⟨FA₁, FA₂, hFA⟩
  rcases hasRowCut_swapMiddleCorners hCC with ⟨FC₁, FC₂, hFC⟩
  have hH_pos : (0 : ℝ) < (g : ℝ) ^ 2 * (w : ℝ) := by
    have : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
    have : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
    positivity
  have hex_perm : ∀ (χ' : RectChoice g),
      Fintype.card (CliqueEdge g × CliqueEdge g) ≤
        2 * ((Finset.univ : Finset (CliqueEdge g × CliqueEdge g)).filter
          (fun rect => χ' rect = false)).card →
      ∃ π : Equiv.Perm (Fin g), ∀ s t : Fin k, s ≠ t →
        bucketPairCost hg (rowCostKernel L_w w χ') s t π ≤ (w' : ℝ) := by
    intro χ' hheavy
    have hmean1 := rowCostKernel_offDiag_mean_le hg2 hLw_le χ' hheavy
    have hmean2 :
        (g : ℝ) * (w : ℝ) + (g : ℝ) ^ 2 * ((L_w : ℝ) + 2 * (w : ℝ)) / 4 ≤
          (ρ - δ) * ((g : ℝ) ^ 2 * (w : ℝ)) := by
      have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
      have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
      have hg_ne : (g : ℝ) ≠ 0 := ne_of_gt hg_pos
      have hw_ne : (w : ℝ) ≠ 0 := ne_of_gt hw_pos
      have hgw : (g : ℝ) * (w : ℝ) = (1 / (g : ℝ)) * ((g : ℝ) ^ 2 * (w : ℝ)) := by
        field_simp [hg_ne]
      have hg2_term :
          (g : ℝ) ^ 2 * ((L_w : ℝ) + 2 * (w : ℝ)) / 4 ≤
            ((12 - 3 * Real.logb 2 3) / 8 + 1 / (4 * (w : ℝ))) * ((g : ℝ) ^ 2 * (w : ℝ)) := by
        have hstep :
            (g : ℝ) ^ 2 * ((L_w : ℝ) + 2 * (w : ℝ)) / 4 ≤
              (g : ℝ) ^ 2 * ((6 - (3 / 2 : ℝ) * Real.logb 2 3) * (w : ℝ) + 1) / 4 := by
          have hg2_nn : 0 ≤ (g : ℝ) ^ 2 := sq_nonneg _
          nlinarith
        have hid :
            (g : ℝ) ^ 2 * ((6 - (3 / 2 : ℝ) * Real.logb 2 3) * (w : ℝ) + 1) / 4 =
              ((12 - 3 * Real.logb 2 3) / 8 + 1 / (4 * (w : ℝ))) *
                ((g : ℝ) ^ 2 * (w : ℝ)) := by
          field_simp [hw_ne]
          ring
        linarith
      nlinarith
    rcases exists_perm_bucket_pair_cost_le hk2 hb1 hg hH_pos hδ_pos hclog_le
      (rowCostKernel_diag L_w w χ') (rowCostKernel_nonneg L_w w χ')
      (rowCostKernel_le_H (by omega) hLw_le χ') (hmean1.trans hmean2) with ⟨π, hπ⟩
    refine ⟨π, fun s t hst => ?_⟩
    rw [hw'_real]
    exact hπ s t hst
  let IsRowHeavy (χ : RectChoice g) : Prop :=
    Fintype.card (CliqueEdge g × CliqueEdge g) ≤
      2 * ((Finset.univ : Finset (CliqueEdge g × CliqueEdge g)).filter
        (fun rect => χ rect = false)).card
  have htranspose_heavy : ∀ χ : RectChoice g, ¬ IsRowHeavy χ → IsRowHeavy (transposeChoice χ) :=
    fun χ hn => (false_count_or_transposeChoice g χ).resolve_left hn
  let owner (χ : RectChoice g) : Fin N → Fin k :=
    if h : IsRowHeavy χ then
      rowOwner hb1 hg hN (Classical.choose (hex_perm χ h))
    else
      fun o =>
        rowOwner hb1 hg hN
          (Classical.choose (hex_perm (transposeChoice χ) (htranspose_heavy χ h)))
          (gridSwapPerm hN o)
  let compress (K : PartyClique N w) (χ : RectChoice g) : PartyClique k w' :=
    if h : IsRowHeavy χ then
      rowCompress hb1 hg hN L_w w A C FA₁ FA₂ χ
        (Classical.choose (hex_perm χ h)) (Classical.choose_spec (hex_perm χ h)) K
    else
      rowCompress hb1 hg hN L_w w
        (swapMiddleCorners C) (swapMiddleCorners A) FC₁ FC₂ (transposeChoice χ)
        (Classical.choose (hex_perm (transposeChoice χ) (htranspose_heavy χ h)))
        (Classical.choose_spec (hex_perm (transposeChoice χ) (htranspose_heavy χ h)))
        (permPartyClique (gridSwapPerm hN) K)
  refine ⟨owner, compress, ?_, ?_, ?_⟩
  · intro χ
    dsimp only [owner]
    by_cases h : IsRowHeavy χ
    · rw [dite_eq_left_of_eq_true (eq_true h)]
      exact isBalancedPartition_rowOwner hb1 hg hN _
    · rw [dite_eq_right_of_eq_false (eq_false h)]
      exact isBalancedPartition_comp_perm (isBalancedPartition_rowOwner hb1 hg hN _) _
  · intro K
    rw [value_eq_sum_rectBranchValue hN A C hsplit K]
    refine Finset.sum_congr rfl fun χ _ => ?_
    dsimp only [compress]
    by_cases h : IsRowHeavy χ
    · rw [dite_eq_left_of_eq_true (eq_true h)]
      exact (rowCompress_value hb1 hg hN L_w w A C FA₁ FA₂ hFA χ _ _ K).symm
    · rw [dite_eq_right_of_eq_false (eq_false h)]
      rw [rowCompress_value hb1 hg hN L_w w (swapMiddleCorners C) (swapMiddleCorners A)
        FC₁ FC₂ hFC (transposeChoice χ) _ _ _]
      exact rectBranchValue_transpose hN A C K χ
  · intro χ s K₁ K₂ hagree
    dsimp only [compress]
    by_cases h : IsRowHeavy χ
    · rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h)]
      refine rowCompress_siteFn_congr hb1 hg hN L_w w A C FA₁ FA₂ χ _ _ s K₁ K₂ fun o ho => ?_
      apply hagree o
      dsimp only [owner]
      rwa [dite_eq_left_of_eq_true (eq_true h)]
    · rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h)]
      refine rowCompress_siteFn_congr hb1 hg hN L_w w
        (swapMiddleCorners C) (swapMiddleCorners A) FC₁ FC₂ (transposeChoice χ) _ _ s
        (permPartyClique (gridSwapPerm hN) K₁)
        (permPartyClique (gridSwapPerm hN) K₂) fun o' ho' => ?_
      funext view'
      unfold permPartyClique
      dsimp only
      have ho_owner : owner χ ((gridSwapPerm hN).symm o') = s := by
        dsimp only [owner]
        rw [dite_eq_right_of_eq_false (eq_false h), Equiv.apply_symm_apply]
        exact ho'
      rw [hagree _ ho_owner]

/-! ## Proof of `Claim.sharpenedCliqueCompressionBeyondNineteenTwentieths` -/

/-- Full proof of `Claim.sharpenedCliqueCompressionBeyondNineteenTwentieths`. -/
public theorem sharpened_clique_compression_beyond_nineteen_twentieths_holds :
    Claim.sharpenedCliqueCompressionBeyondNineteenTwentieths := by
  intro p q hp1 hpq hratio
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
  let α₀ : ℝ := (12 - 3 * Real.logb 2 3) / 8
  let ρ : ℝ := (p : ℝ) / (q : ℝ)
  let δ : ℝ := (ρ - α₀) / 4
  have hδ_pos : 0 < δ := by dsimp [δ, ρ, α₀]; linarith
  let k₀ : ℕ := max 2 (⌈1 / δ⌉₊ + 1)
  let w₀ : ℕ := ⌈1 / (4 * δ)⌉₊ + 1
  let C_b : ℕ := ⌈8 / δ ^ 2⌉₊ + 1
  refine ⟨k₀, w₀, C_b, le_max_left _ _, by dsimp [w₀]; omega, by dsimp [C_b]; omega, ?_⟩
  intro k w hk hw
  dsimp only
  let b : ℕ := q * (C_b * Nat.clog 2 k + 1)
  let g : ℕ := k * b
  let N : ℕ := g ^ 2
  let w' : ℕ := p * k ^ 2 * b ^ 4 * w / q
  have hqw' : q * w' = p * (k * b ^ 2) ^ 2 * w := by
    have hdvd : q ∣ p * k ^ 2 * b ^ 4 * w := by
      refine ⟨p * k ^ 2 * (q ^ 3 * (C_b * Nat.clog 2 k + 1) ^ 4) * w, ?_⟩
      dsimp [b]
      ring
    dsimp [w']
    rw [Nat.mul_div_cancel' hdvd]
    ring
  refine ⟨hqw', ?_⟩
  have hk2 : 2 ≤ k := le_trans (le_max_left 2 _) hk
  have hw1 : 1 ≤ w := le_trans (by dsimp [w₀]; omega) hw
  have hb1 : 1 ≤ b := by
    dsimp [b]
    have : 1 ≤ q := by omega
    have : 1 ≤ C_b * Nat.clog 2 k + 1 := by omega
    nlinarith
  have h1g : 1 / (g : ℝ) ≤ δ := by
    have hk_gt : (1 / δ : ℝ) < (k : ℝ) := by
      have h1 : ⌈1 / δ⌉₊ + 1 ≤ k := le_trans (le_max_right 2 _) hk
      have h2 := Nat.le_ceil (1 / δ)
      have h1_cast : ((⌈1 / δ⌉₊ + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast h1
      push_cast at h1_cast
      linarith
    have hg_ge_k : (k : ℝ) ≤ (g : ℝ) := by
      have : k ≤ g := by dsimp [g]; nlinarith
      exact_mod_cast this
    have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by dsimp [g]; nlinarith : 0 < g)
    rw [div_le_iff₀ hg_pos]
    have := (div_lt_iff₀ hδ_pos).mp (lt_of_lt_of_le hk_gt hg_ge_k)
    linarith
  have h1w : 1 / (4 * (w : ℝ)) ≤ δ := by
    have hw_gt : (1 / (4 * δ) : ℝ) < (w : ℝ) := by
      have h2 := Nat.le_ceil (1 / (4 * δ))
      have hw_cast : ((⌈1 / (4 * δ)⌉₊ + 1 : ℕ) : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
      push_cast at hw_cast
      linarith
    have hw4_pos : (0 : ℝ) < 4 * (w : ℝ) := by
      have : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
      linarith
    rw [div_le_iff₀ hw4_pos]
    have h4δ : 0 < 4 * δ := by linarith
    have := (div_lt_iff₀ h4δ).mp hw_gt
    linarith
  have hclog_le : 8 * (Nat.clog 2 k : ℝ) ≤ δ ^ 2 * (b : ℝ) := by
    have hCb : 8 / δ ^ 2 ≤ (C_b : ℝ) := by
      dsimp [C_b]
      have := Nat.le_ceil (8 / δ ^ 2)
      push_cast
      linarith
    have h1 : 8 ≤ (C_b : ℝ) * δ ^ 2 := by
      have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ_pos
      exact (div_le_iff₀ hδ2).mp hCb
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
    have hCb_nn : (0 : ℝ) ≤ (C_b : ℝ) := Nat.cast_nonneg _
    have hcl_nn : (0 : ℝ) ≤ (Nat.clog 2 k : ℝ) := Nat.cast_nonneg _
    have hb_ge : (C_b : ℝ) * (Nat.clog 2 k : ℝ) ≤ (b : ℝ) := by
      have hnat : C_b * Nat.clog 2 k ≤ b :=
        (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by omega))
      exact_mod_cast hnat
    have hδ2_nn : 0 ≤ δ ^ 2 := sq_nonneg δ
    nlinarith
  have hw'_real : (w' : ℝ) = ρ * (b : ℝ) ^ 2 * ((g : ℝ) ^ 2 * (w : ℝ)) := by
    have hqcast : (q : ℝ) * (w' : ℝ) = (p : ℝ) * ((k : ℝ) * (b : ℝ) ^ 2) ^ 2 * (w : ℝ) := by
      exact_mod_cast hqw'
    have hg_cast : (g : ℝ) = (k : ℝ) * (b : ℝ) := by dsimp [g]; push_cast; rfl
    rw [hg_cast]
    dsimp [ρ]
    apply mul_left_cancel₀ hq_ne
    rw [hqcast]
    field_simp [hq_ne]
  exact exists_clique_compression_of_bounds hk2 hb1 hw1 (rfl : g = k * b) (rfl : N = g ^ 2)
    (crossingCutWidth_le_two_mul hw1) (crossingCutWidth_lt_add_one w)
    ((frobenius_jordan_crossing_filtration_and_cut_holds.2.2 hw1).2.2.2)
    hδ_pos (by dsimp [δ, α₀]; ring) h1g h1w hclog_le hw'_real

end TruthMines.Results.FrobeniusJordanCrossingWires
