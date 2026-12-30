module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TruthMines.Core.Combinatorics.OrderStatisticTuran

/-!
# Closed-Form Non-Recursive Finite Bounds for Turán `(r + ρ, r)`-Systems

Starting from the discrete calibrated bipartite order-statistic double-counting
theorem `turanRatio_le_calibrated_discrete` in
`TruthMines.Core.Combinatorics.OrderStatisticTuran`, this module establishes:

1. the exact discrete layer-cake identity `layer_cake_monotone_pow_sum` and its
   continuous-profile upper bound `turanRatio_le_continuous_profile`;
2. the closed-form variational upper bound `calibratedDensity N₁ N₂` (`F(N₁, N₂)`)
   for `T(n, r + ρ, r) / C(n, r)` and `t(r + ρ, r)`, valid non-recursively for
   **all** `n ≥ r + ρ` and **all** block sizes `ρ ≤ k₂ ≤ k₁ ≤ r` with
   `k₁ + k₂ ≤ r + ρ` (`turanRatio_le_calibratedDensity`,
   `turanNumber_le_calibratedDensity_mul_choose`,
   `turanDensity_le_calibratedDensity`), recovering Proposition 5.1 of
   Gao, Kuang, Pikhurko, and Wang (`arXiv:2608.23967v1`, 25 Aug 2026) when
   `k₁ = k₂ = ⌊(r + ρ) / 2⌋` (`calibratedDensity_diag`);
3. elementary logarithmic bounds `calibratedDensity_one_le` and
   `calibratedDensity_lt_two_add_log_div`, together with an odd-total-order
   refinement of the symmetric two-block order-statistic bound
   `2 / (1 + C(⌊(r + ρ) / 2⌋, ρ))` of Gao–Kuang–Pikhurko–Wang Theorem 1.1 and
   Proposition 5.1 whenever `r + ρ` is odd (`r ≥ ρ + 1`, `ρ ≥ 1`, `n ≥ r + ρ`)
   via `calibratedDensity_lt_diag_of_gt`, `turanRatio_lt_gkpw_of_odd`, and
   `turanDensity_lt_gkpw_of_odd` (at `ρ = 1`, even `r`, this refines `4 / (r + 2)`
   by a lower-order `O(1 / r^2)` term while preserving the asymptotic constant `4`,
   and specialized small-`r` constructions such as Giraud's `t(5, 4) ≤ 5 / 16` can
   give tighter values; for fixed `ρ ≥ 2`, optimizing the block ratio yields the
   strict leading-constant improvement `eventually_turanRatio_lt_gkpw` and
   `muStar_lt_gkpw` in `AsymptoticRecords.lean`).
-/

set_option autoImplicit false

open scoped BigOperators
open TruthMines.Core.Combinatorics.OrderStatisticTuran

@[expose] public section

namespace TruthMines.Results.CalibratedTuranSystems

/-! ## Section 1: Exact Layer-Cake Identity and Continuous-Profile Reduction -/

lemma card_fin_lt (Q m : ℕ) (hm : m ≤ Q) :
    (Finset.univ.filter (fun v : Fin Q => v.1 < m)).card = m := by
  conv_rhs => rw [← Finset.card_range m]
  refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
  · intro v hv
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hv).2
  · intro v₁ _ v₂ _ h; exact Fin.ext h
  · intro k hk
    have hkm : k < m := Finset.mem_range.mp hk
    refine ⟨⟨k, lt_of_lt_of_le hkm hm⟩, ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkm⟩

/-- Exact discrete layer-cake identity for monotone thresholds `τ : ℕ → ℕ`
bounded by `Q₂` on `Fin Q₁` (with `0 < N₁`). -/
lemma layer_cake_monotone_pow_sum (Q₁ Q₂ : ℕ) {N₁ : ℕ} (hN₁ : 0 < N₁)
    {τ : ℕ → ℕ} (hτ : Monotone τ) (hτ_bound : ∀ i < Q₁, τ i ≤ Q₂) :
    (∑ v : Fin Q₂,
      (Finset.univ.filter (fun i : Fin Q₁ => v.1 < τ i.1)).card ^ N₁) =
    ∑ i : Fin Q₁,
      τ i.1 * ((Q₁ - i.1) ^ N₁ - (Q₁ - 1 - i.1) ^ N₁) := by
  induction Q₁ generalizing τ with
  | zero =>
      simp [Nat.zero_pow hN₁]
  | succ Q ih =>
      let τ' : ℕ → ℕ := fun j => τ (j + 1)
      have hτ' : Monotone τ' := fun a b hab => hτ (Nat.add_le_add_right hab 1)
      have hτ'_bound : ∀ j < Q, τ' j ≤ Q₂ := fun j hj => hτ_bound (j + 1) (by omega)
      have hrec := ih hτ' hτ'_bound
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, Nat.sub_zero, Nat.add_sub_cancel]
      have htail :
          (∑ j : Fin Q, τ (j.1 + 1) * ((Q + 1 - (j.1 + 1)) ^ N₁ - (Q - (j.1 + 1)) ^ N₁)) =
          (∑ j : Fin Q, τ' j.1 * ((Q - j.1) ^ N₁ - (Q - 1 - j.1) ^ N₁)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have h1 : Q + 1 - (j.1 + 1) = Q - j.1 := by omega
        have h2 : Q - (j.1 + 1) = Q - 1 - j.1 := by omega
        rw [h1, h2]
      rw [htail, ← hrec]
      have hv_split : ∀ v : Fin Q₂,
          (Finset.univ.filter (fun i : Fin (Q + 1) => v.1 < τ i.1)).card ^ N₁ =
          (if v.1 < τ 0 then (Q + 1) ^ N₁ - Q ^ N₁ else 0) +
            (Finset.univ.filter (fun j : Fin Q => v.1 < τ' j.1)).card ^ N₁ := by
        intro v
        by_cases hv : v.1 < τ 0
        · have hall₁ : (Finset.univ.filter (fun i : Fin (Q + 1) => v.1 < τ i.1)) =
              Finset.univ := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            exact lt_of_lt_of_le hv (hτ (Nat.zero_le i.1))
          have hall₂ : (Finset.univ.filter (fun j : Fin Q => v.1 < τ' j.1)) =
              Finset.univ := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            exact lt_of_lt_of_le hv (hτ (Nat.zero_le (j.1 + 1)))
          simp only [hv, ↓reduceIte]
          rw [hall₁, hall₂, Finset.card_univ, Finset.card_univ,
            Fintype.card_fin, Fintype.card_fin]
          have hpow_le : Q ^ N₁ ≤ (Q + 1) ^ N₁ :=
            Nat.pow_le_pow_left (Nat.le_succ Q) N₁
          omega
        · simp only [hv, ↓reduceIte, zero_add]
          congr 1
          refine Finset.card_bij
            (fun i hi => ⟨i.1 - 1, by
              have hne : i.1 ≠ 0 := by
                intro h0
                apply hv
                have := (Finset.mem_filter.mp hi).2
                simpa [h0] using this
              omega⟩) ?_ ?_ ?_
          · intro i hi
            have hlt : v.1 < τ i.1 := (Finset.mem_filter.mp hi).2
            have hne : i.1 ≠ 0 := fun h0 => hv (by simpa [h0] using hlt)
            have hi_eq : (i.1 - 1) + 1 = i.1 := by omega
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [τ']; rw [hi_eq]; exact hlt⟩
          · intro i₁ hi₁ i₂ hi₂ h
            have hne₁ : i₁.1 ≠ 0 := fun h0 => hv (by simpa [h0] using (Finset.mem_filter.mp hi₁).2)
            have hne₂ : i₂.1 ≠ 0 := fun h0 => hv (by simpa [h0] using (Finset.mem_filter.mp hi₂).2)
            have hv_eq := congrArg Fin.val h
            dsimp only at hv_eq
            exact Fin.ext (by omega)
          · intro j hj
            have hlt : v.1 < τ (j.1 + 1) := (Finset.mem_filter.mp hj).2
            refine ⟨⟨j.1 + 1, by omega⟩, ?_, ?_⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
            · apply Fin.ext; dsimp only; omega
      simp_rw [hv_split]
      rw [Finset.sum_add_distrib]
      congr 1
      have hsum_if :
          (∑ v : Fin Q₂, if v.1 < τ 0 then (Q + 1) ^ N₁ - Q ^ N₁ else 0) =
          (Finset.univ.filter (fun v : Fin Q₂ => v.1 < τ 0)).card *
            ((Q + 1) ^ N₁ - Q ^ N₁) := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      rw [hsum_if, card_fin_lt Q₂ (τ 0) (hτ_bound 0 (Nat.succ_pos Q))]

lemma pow_add_sub_pow_le {a δ : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1)
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (m : ℕ) :
    (a + δ) ^ m - a ^ m ≤ (m : ℝ) * (2 : ℝ) ^ m * δ := by
  rcases eq_or_lt_of_le hδ₀ with rfl | hδ_pos
  · simp
  cases m with
  | zero => simp
  | succ k =>
      have hab : a < a + δ := by linarith
      have hcont : ContinuousOn (fun x : ℝ => x ^ (k + 1)) (Set.Icc a (a + δ)) :=
        (continuous_pow (k + 1)).continuousOn
      have hdiff : ∀ x ∈ Set.Ioo a (a + δ),
          HasDerivAt (fun t : ℝ => t ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * x ^ k) x := by
        intro x _
        simpa using hasDerivAt_pow (k + 1) x
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ (k + 1))
        (fun x : ℝ => ((k + 1 : ℕ) : ℝ) * x ^ k) hab hcont hdiff
      have hdiff_eq : (a + δ) ^ (k + 1) - a ^ (k + 1) = (((k + 1 : ℕ) : ℝ) * c ^ k) * δ := by
        have hne : (a + δ) - a ≠ 0 := by linarith
        have := (eq_div_iff hne).mp hslope
        linarith
      rw [hdiff_eq]
      have hc₀ : 0 ≤ c := le_trans ha₀ (le_of_lt hc.1)
      have hc₂ : c ≤ 2 := by linarith [hc.2]
      have hck : c ^ k ≤ (2 : ℝ) ^ (k + 1) := by
        calc c ^ k ≤ (2 : ℝ) ^ k := pow_le_pow_left₀ hc₀ hc₂ k
          _ ≤ (2 : ℝ) ^ (k + 1) := by
              rw [pow_succ]
              linarith [ (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k) ]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hck (by positivity)) (le_of_lt hδ_pos)

/-- Continuous-profile reduction: for any `n ≥ r + ρ`, `ρ ≤ k₁ ≤ r`, `ρ ≤ k₂ ≤ r`
with `k₁ + k₂ ≤ r + ρ`, positive resolution `Q₁ ≥ 1`, and monotone profile
`y : ℕ → ℝ` taking values in `[0, 1]` on `{0, ..., Q₁ - 1}`,
`T(n, r + ρ, r) / C(n, r)` is bounded by the `Q₁`-point continuous calibration sum. -/
theorem turanRatio_le_continuous_profile {n r k₁ k₂ ρ Q₁ : ℕ}
    (hn : r + ρ ≤ n) (hk₁ : ρ ≤ k₁) (hk₁r : k₁ ≤ r)
    (hk₂ : ρ ≤ k₂) (hk₂r : k₂ ≤ r) (hsum : k₁ + k₂ ≤ r + ρ)
    (hQ₁ : 0 < Q₁)
    {y : ℕ → ℝ} (hy_mono : Monotone y)
    (hy_nonneg : ∀ i < Q₁, 0 ≤ y i) (hy_le_one : ∀ i < Q₁, y i ≤ 1) :
    let N₁ := k₁.choose ρ
    let N₂ := k₂.choose ρ
    turanRatio n (r + ρ) r ≤
      (∑ i : Fin Q₁, (1 - y i.1) ^ N₂) / (Q₁ : ℝ) +
      ∑ i : Fin Q₁,
        y i.1 * ((((Q₁ - i.1 : ℕ) : ℝ) / (Q₁ : ℝ)) ^ N₁ -
          (((Q₁ - 1 - i.1 : ℕ) : ℝ) / (Q₁ : ℝ)) ^ N₁) := by
  intro N₁ N₂
  have hN₁_pos : 0 < N₁ := Nat.choose_pos hk₁
  apply le_of_forall_pos_le_add
  intro ε hε
  let C : ℝ := (N₂ : ℝ) * (2 : ℝ) ^ N₂ + 1
  have hC_pos : 0 < C := by positivity
  let Q₂ : ℕ := Nat.ceil (C / ε) + 1
  have hQ₂_pos : 0 < Q₂ := by omega
  have hQ₂R_pos : (0 : ℝ) < (Q₂ : ℝ) := by exact_mod_cast hQ₂_pos
  have hinv_le_one : (1 : ℝ) / (Q₂ : ℝ) ≤ 1 := by
    rw [div_le_one hQ₂R_pos]
    exact_mod_cast (by omega : 1 ≤ Q₂)
  have hC_div_le : C / (Q₂ : ℝ) ≤ ε := by
    rw [div_le_iff₀ hQ₂R_pos]
    have hceil : C / ε ≤ (Nat.ceil (C / ε) : ℝ) := Nat.le_ceil (C / ε)
    have hle : (Nat.ceil (C / ε) : ℝ) ≤ (Q₂ : ℝ) := by
      exact_mod_cast (Nat.le_succ (Nat.ceil (C / ε)))
    have := mul_le_mul_of_nonneg_right (hceil.trans hle) (le_of_lt hε)
    rw [div_mul_cancel₀ C (ne_of_gt hε)] at this
    linarith
  let yClamp : ℕ → ℝ := fun i => y (min i (Q₁ - 1))
  have hyClamp_mono : Monotone yClamp := fun a b hab =>
    hy_mono (min_le_min_right (Q₁ - 1) hab)
  let τ : ℕ → ℕ := fun i => Nat.floor ((Q₂ : ℝ) * yClamp i)
  have hτ_mono : Monotone τ := fun a b hab =>
    Nat.floor_mono (mul_le_mul_of_nonneg_left (hyClamp_mono hab) (le_of_lt hQ₂R_pos))
  have hτ_bound : ∀ i < Q₁, τ i ≤ Q₂ := by
    intro i hi
    have heq : yClamp i = y i := by
      dsimp only [yClamp]; congr 1; omega
    have hle : (Q₂ : ℝ) * yClamp i ≤ (Q₂ : ℝ) := by
      rw [heq]
      calc (Q₂ : ℝ) * y i ≤ (Q₂ : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left (hy_le_one i hi) (le_of_lt hQ₂R_pos)
        _ = (Q₂ : ℝ) := mul_one _
    exact Nat.floor_le_of_le hle
  have hdisc := turanRatio_le_calibrated_discrete hn hk₁ hk₁r hk₂ hk₂r hsum
    hQ₁ hQ₂_pos hτ_mono hτ_bound
  have hlc := layer_cake_monotone_pow_sum Q₁ Q₂ hN₁_pos hτ_mono hτ_bound
  have hterm1 :
      (∑ i : Fin Q₁, ((Q₂ - τ i.1 : ℕ) : ℝ) ^ N₂) / ((Q₁ : ℝ) * (Q₂ : ℝ) ^ N₂) ≤
      (∑ i : Fin Q₁, (1 - y i.1) ^ N₂) / (Q₁ : ℝ) + ε := by
    have hQ₁R_pos : (0 : ℝ) < (Q₁ : ℝ) := by exact_mod_cast hQ₁
    have hrew :
        (∑ i : Fin Q₁, ((Q₂ - τ i.1 : ℕ) : ℝ) ^ N₂) / ((Q₁ : ℝ) * (Q₂ : ℝ) ^ N₂) =
        (∑ i : Fin Q₁, (((Q₂ - τ i.1 : ℕ) : ℝ) / (Q₂ : ℝ)) ^ N₂) / (Q₁ : ℝ) := by
      rw [mul_comm (Q₁ : ℝ), ← div_div]
      congr 1
      rw [div_eq_iff (by positivity : (Q₂ : ℝ) ^ N₂ ≠ 0)]
      have : (∑ i : Fin Q₁, (((Q₂ - τ i.1 : ℕ) : ℝ) / (Q₂ : ℝ)) ^ N₂) * (Q₂ : ℝ) ^ N₂ =
          ∑ i : Fin Q₁, ((Q₂ - τ i.1 : ℕ) : ℝ) ^ N₂ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [div_pow, div_mul_cancel₀ _ (by positivity)]
      exact this.symm
    rw [hrew]
    have hsum_le :
        (∑ i : Fin Q₁, (((Q₂ - τ i.1 : ℕ) : ℝ) / (Q₂ : ℝ)) ^ N₂) ≤
        ∑ i : Fin Q₁, ((1 - y i.1) ^ N₂ + ε) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have heq : yClamp i.1 = y i.1 := by
        dsimp only [yClamp]; congr 1; omega
      have hτ_le : τ i.1 ≤ Q₂ := hτ_bound i.1 i.2
      have hcast_sub : ((Q₂ - τ i.1 : ℕ) : ℝ) = (Q₂ : ℝ) - (τ i.1 : ℝ) :=
        Nat.cast_sub hτ_le
      have hlt_floor : (Q₂ : ℝ) * y i.1 - 1 < (τ i.1 : ℝ) := by
        have : (Q₂ : ℝ) * yClamp i.1 < (τ i.1 : ℝ) + 1 :=
          Nat.lt_floor_add_one ((Q₂ : ℝ) * yClamp i.1)
        rw [heq] at this
        linarith
      have hquot_le : ((Q₂ - τ i.1 : ℕ) : ℝ) / (Q₂ : ℝ) ≤ (1 - y i.1) + 1 / (Q₂ : ℝ) := by
        rw [hcast_sub, sub_div, div_self (ne_of_gt hQ₂R_pos)]
        have : y i.1 - 1 / (Q₂ : ℝ) ≤ (τ i.1 : ℝ) / (Q₂ : ℝ) := by
          rw [le_div_iff₀ hQ₂R_pos]
          have : (y i.1 - 1 / (Q₂ : ℝ)) * (Q₂ : ℝ) = (Q₂ : ℝ) * y i.1 - 1 := by
            field_simp [ne_of_gt hQ₂R_pos]
          linarith
        linarith
      have hquot_nonneg : 0 ≤ ((Q₂ - τ i.1 : ℕ) : ℝ) / (Q₂ : ℝ) := by positivity
      calc (((Q₂ - τ i.1 : ℕ) : ℝ) / (Q₂ : ℝ)) ^ N₂
          ≤ ((1 - y i.1) + 1 / (Q₂ : ℝ)) ^ N₂ :=
            pow_le_pow_left₀ hquot_nonneg hquot_le N₂
        _ ≤ (1 - y i.1) ^ N₂ + (N₂ : ℝ) * (2 : ℝ) ^ N₂ * (1 / (Q₂ : ℝ)) := by
            have := pow_add_sub_pow_le
              (by linarith [hy_le_one i.1 i.2] : 0 ≤ 1 - y i.1)
              (by linarith [hy_nonneg i.1 i.2] : 1 - y i.1 ≤ 1)
              (by positivity : 0 ≤ 1 / (Q₂ : ℝ)) hinv_le_one N₂
            linarith
        _ ≤ (1 - y i.1) ^ N₂ + C / (Q₂ : ℝ) := by
            have : (N₂ : ℝ) * (2 : ℝ) ^ N₂ * (1 / (Q₂ : ℝ)) ≤ C / (Q₂ : ℝ) := by
              dsimp only [C]
              rw [mul_one_div]
              exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hQ₂R_pos)
            linarith
        _ ≤ (1 - y i.1) ^ N₂ + ε := by linarith
    calc (∑ i : Fin Q₁, (((Q₂ - τ i.1 : ℕ) : ℝ) / (Q₂ : ℝ)) ^ N₂) / (Q₁ : ℝ)
        ≤ (∑ i : Fin Q₁, ((1 - y i.1) ^ N₂ + ε)) / (Q₁ : ℝ) :=
          div_le_div_of_nonneg_right hsum_le (le_of_lt hQ₁R_pos)
      _ = (∑ i : Fin Q₁, (1 - y i.1) ^ N₂) / (Q₁ : ℝ) + ε := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, add_div,
            mul_div_cancel_left₀ ε (ne_of_gt hQ₁R_pos)]
  have hterm2 :
      (∑ v : Fin Q₂,
        (((Finset.univ.filter (fun i : Fin Q₁ => v.1 < τ i.1)).card : ℕ) : ℝ) ^ N₁) /
        ((Q₂ : ℝ) * (Q₁ : ℝ) ^ N₁) ≤
      ∑ i : Fin Q₁,
        y i.1 * ((((Q₁ - i.1 : ℕ) : ℝ) / (Q₁ : ℝ)) ^ N₁ -
          (((Q₁ - 1 - i.1 : ℕ) : ℝ) / (Q₁ : ℝ)) ^ N₁) := by
    have hcast_lc :
        (∑ v : Fin Q₂,
          (((Finset.univ.filter (fun i : Fin Q₁ => v.1 < τ i.1)).card : ℕ) : ℝ) ^ N₁) =
        ∑ i : Fin Q₁,
          (τ i.1 : ℝ) * (((Q₁ - i.1 : ℕ) : ℝ) ^ N₁ - ((Q₁ - 1 - i.1 : ℕ) : ℝ) ^ N₁) := by
      have hcast := congrArg (fun m : ℕ => (m : ℝ)) hlc
      push_cast at hcast
      rw [hcast]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hle_pow : (Q₁ - 1 - i.1) ^ N₁ ≤ (Q₁ - i.1) ^ N₁ :=
        Nat.pow_le_pow_left (by omega) N₁
      rw [Nat.cast_sub hle_pow]
      push_cast
      rfl
    rw [hcast_lc, div_eq_mul_inv, Finset.sum_mul]
    simp_rw [← div_eq_mul_inv]
    refine Finset.sum_le_sum fun i _ => ?_
    have heq : yClamp i.1 = y i.1 := by
      dsimp only [yClamp]; congr 1; omega
    have hτ_le_y : (τ i.1 : ℝ) / (Q₂ : ℝ) ≤ y i.1 := by
      rw [div_le_iff₀ hQ₂R_pos]
      have hnn : 0 ≤ (Q₂ : ℝ) * yClamp i.1 := by
        rw [heq]; exact mul_nonneg (le_of_lt hQ₂R_pos) (hy_nonneg i.1 i.2)
      have hfl : (τ i.1 : ℝ) ≤ (Q₂ : ℝ) * y i.1 := by
        dsimp only [τ]
        rw [← heq]
        exact Nat.floor_le hnn
      linarith
    have hdiff_eq :
        (((Q₁ - i.1 : ℕ) : ℝ) ^ N₁ - ((Q₁ - 1 - i.1 : ℕ) : ℝ) ^ N₁) / (Q₁ : ℝ) ^ N₁ =
        (((Q₁ - i.1 : ℕ) : ℝ) / (Q₁ : ℝ)) ^ N₁ -
          (((Q₁ - 1 - i.1 : ℕ) : ℝ) / (Q₁ : ℝ)) ^ N₁ := by
      rw [sub_div, div_pow, div_pow]
    have hdiff_nonneg :
        0 ≤ (((Q₁ - i.1 : ℕ) : ℝ) / (Q₁ : ℝ)) ^ N₁ -
          (((Q₁ - 1 - i.1 : ℕ) : ℝ) / (Q₁ : ℝ)) ^ N₁ := by
      rw [← hdiff_eq]
      apply div_nonneg
      · have : ((Q₁ - 1 - i.1 : ℕ) : ℝ) ^ N₁ ≤ ((Q₁ - i.1 : ℕ) : ℝ) ^ N₁ := by
          exact_mod_cast Nat.pow_le_pow_left (by omega) N₁
        linarith
      · positivity
    have hsplit :
        ((τ i.1 : ℝ) * (((Q₁ - i.1 : ℕ) : ℝ) ^ N₁ - ((Q₁ - 1 - i.1 : ℕ) : ℝ) ^ N₁)) /
          ((Q₂ : ℝ) * (Q₁ : ℝ) ^ N₁) =
        ((τ i.1 : ℝ) / (Q₂ : ℝ)) *
          ((((Q₁ - i.1 : ℕ) : ℝ) ^ N₁ - ((Q₁ - 1 - i.1 : ℕ) : ℝ) ^ N₁) / (Q₁ : ℝ) ^ N₁) := by
      rw [mul_div_mul_comm]
    rw [hsplit, hdiff_eq]
    exact mul_le_mul_of_nonneg_right hτ_le_y hdiff_nonneg
  linarith [hdisc, hterm1, hterm2]

/-! ## Section 2: Power-Law Riemann Telescoping and Master Closed-Form Bound -/

/-- Left and right Riemann-sum bounds for `x ^ γ` (`0 < γ`) on `[0, 1]` with
`M ≥ 1` equal subintervals, proved directly via the Mean Value Theorem on
`x ↦ x ^ (γ + 1) / (γ + 1)` and telescoping. -/
lemma rpow_riemann_bounds {γ : ℝ} (hγ : 0 < γ) {M : ℕ} (hM : 0 < M) :
    (∑ k ∈ Finset.range M, (((k : ℝ) / (M : ℝ)) ^ γ)) / (M : ℝ) ≤ 1 / (γ + 1) ∧
    1 / (γ + 1) - 1 / (M : ℝ) ≤
      (∑ k ∈ Finset.range M, (((k : ℝ) / (M : ℝ)) ^ γ)) / (M : ℝ) := by
  have hMR_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hγ_nn : 0 ≤ γ := le_of_lt hγ
  have hγ1_pos : (0 : ℝ) < γ + 1 := by linarith
  let F : ℝ → ℝ := fun x => x ^ (γ + 1) / (γ + 1)
  have hF_deriv : ∀ x : ℝ, HasDerivAt F (x ^ γ) x := by
    intro x
    have h1 : 1 ≤ γ + 1 := by linarith
    have hd := (Real.hasDerivAt_rpow_const (x := x) (p := γ + 1) (Or.inr h1)).div_const (γ + 1)
    have hsimp : (γ + 1) * x ^ (γ + 1 - 1) / (γ + 1) = x ^ γ := by
      have : γ + 1 - 1 = γ := by ring
      rw [this, mul_div_cancel_left₀ _ (ne_of_gt hγ1_pos)]
    rwa [hsimp] at hd
  have hF_cont : Continuous F :=
    (show Differentiable ℝ F from fun x => (hF_deriv x).differentiableAt).continuous
  have hstep : ∀ k : ℕ,
      (((k : ℝ) / (M : ℝ)) ^ γ) * (1 / (M : ℝ)) ≤
        F (((k + 1 : ℕ) : ℝ) / (M : ℝ)) - F ((k : ℝ) / (M : ℝ)) ∧
      F (((k + 1 : ℕ) : ℝ) / (M : ℝ)) - F ((k : ℝ) / (M : ℝ)) ≤
        ((((k + 1 : ℕ) : ℝ) / (M : ℝ)) ^ γ) * (1 / (M : ℝ)) := by
    intro k
    let a : ℝ := (k : ℝ) / (M : ℝ)
    let b : ℝ := ((k + 1 : ℕ) : ℝ) / (M : ℝ)
    have ha_nonneg : 0 ≤ a := by positivity
    have hba : b - a = 1 / (M : ℝ) := by
      dsimp only [a, b]
      push_cast
      ring
    have hab : a < b := by
      have : 0 < b - a := by rw [hba]; positivity
      linarith
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F (fun x => x ^ γ) hab
      hF_cont.continuousOn (fun x _ => hF_deriv x)
    have hdiff : F b - F a = (c ^ γ) * (1 / (M : ℝ)) := by
      have hne : b - a ≠ 0 := by linarith
      have := (eq_div_iff hne).mp hslope
      rw [hba] at this
      linarith
    rw [hdiff]
    have hac : a ^ γ ≤ c ^ γ := Real.rpow_le_rpow ha_nonneg (le_of_lt hc.1) hγ_nn
    have hcb : c ^ γ ≤ b ^ γ :=
      Real.rpow_le_rpow (le_trans ha_nonneg (le_of_lt hc.1)) (le_of_lt hc.2) hγ_nn
    exact ⟨mul_le_mul_of_nonneg_right hac (by positivity),
      mul_le_mul_of_nonneg_right hcb (by positivity)⟩
  have htele :
      (∑ k ∈ Finset.range M,
        (F (((k + 1 : ℕ) : ℝ) / (M : ℝ)) - F ((k : ℝ) / (M : ℝ)))) =
      1 / (γ + 1) := by
    have := Finset.sum_range_sub (fun k : ℕ => F ((k : ℝ) / (M : ℝ))) M
    rw [this]
    dsimp only [F]
    rw [Nat.cast_zero, zero_div, div_self (ne_of_gt hMR_pos),
      Real.one_rpow, Real.zero_rpow (ne_of_gt hγ1_pos), zero_div, sub_zero]
  constructor
  · have h1 :
        (∑ k ∈ Finset.range M, (((k : ℝ) / (M : ℝ)) ^ γ)) / (M : ℝ) =
        ∑ k ∈ Finset.range M, (((k : ℝ) / (M : ℝ)) ^ γ) * (1 / (M : ℝ)) := by
      rw [div_eq_mul_one_div, Finset.sum_mul]
    rw [h1, ← htele]
    exact Finset.sum_le_sum fun k _ => (hstep k).1
  · have hshift :
        (∑ k ∈ Finset.range M, ((((k + 1 : ℕ) : ℝ) / (M : ℝ)) ^ γ) * (1 / (M : ℝ))) =
        (∑ k ∈ Finset.range M, (((k : ℝ) / (M : ℝ)) ^ γ)) / (M : ℝ) + 1 / (M : ℝ) := by
      have hsum_succ := Finset.sum_range_succ' (fun k : ℕ => (((k : ℝ) / (M : ℝ)) ^ γ)) M
      have hsum_succ2 := Finset.sum_range_succ (fun k : ℕ => (((k : ℝ) / (M : ℝ)) ^ γ)) M
      have h0 : (((0 : ℕ) : ℝ) / (M : ℝ)) ^ γ = 0 := by
        rw [Nat.cast_zero, zero_div, Real.zero_rpow (ne_of_gt hγ)]
      have hM1 : (((M : ℕ) : ℝ) / (M : ℝ)) ^ γ = 1 := by
        rw [div_self (ne_of_gt hMR_pos), Real.one_rpow]
      have hexact :
          (∑ k ∈ Finset.range M, ((((k + 1 : ℕ) : ℝ) / (M : ℝ)) ^ γ)) =
          (∑ k ∈ Finset.range M, (((k : ℝ) / (M : ℝ)) ^ γ)) + 1 := by
        linarith [hsum_succ, hsum_succ2, h0, hM1]
      rw [← Finset.sum_mul, hexact, add_mul, one_mul, ← div_eq_mul_one_div]
    have hub : 1 / (γ + 1) ≤
        ∑ k ∈ Finset.range M, ((((k + 1 : ℕ) : ℝ) / (M : ℝ)) ^ γ) * (1 / (M : ℝ)) := by
      rw [← htele]
      exact Finset.sum_le_sum fun k _ => (hstep k).2
    linarith [hshift, hub]

lemma pow_step_ge_deriv {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (m : ℕ) (hm : 0 < m) :
    (m : ℝ) * a ^ (m - 1) * (b - a) ≤ b ^ m - a ^ m := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  cases m with
  | zero => omega
  | succ k =>
      have hcont : ContinuousOn (fun x : ℝ => x ^ (k + 1)) (Set.Icc a b) :=
        (continuous_pow (k + 1)).continuousOn
      have hdiff : ∀ x ∈ Set.Ioo a b,
          HasDerivAt (fun t : ℝ => t ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * x ^ k) x :=
        fun x _ => by simpa using hasDerivAt_pow (k + 1) x
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ (k + 1))
        (fun x : ℝ => ((k + 1 : ℕ) : ℝ) * x ^ k) hlt hcont hdiff
      have hne : b - a ≠ 0 := by linarith
      have heq : b ^ (k + 1) - a ^ (k + 1) = (((k + 1 : ℕ) : ℝ) * c ^ k) * (b - a) := by
        have := (eq_div_iff hne).mp hslope
        linarith
      rw [heq, Nat.add_sub_cancel]
      have hack : a ^ k ≤ c ^ k := pow_le_pow_left₀ ha (le_of_lt hc.1) k
      have hba_nn : 0 ≤ b - a := by linarith
      have hk_nn : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hack hk_nn) hba_nn

lemma sum_fin_split_suffix {Q₁ M : ℕ} (hM : M ≤ Q₁) (g : ℕ → ℝ) :
    (∑ i : Fin Q₁, g i.1) =
      (∑ i ∈ Finset.range (Q₁ - M), g i) +
      (∑ k ∈ Finset.range M, g (Q₁ - 1 - k)) := by
  rw [Fin.sum_univ_eq_sum_range]
  have hsplit : Q₁ = (Q₁ - M) + M := by omega
  conv_lhs => rw [hsplit]
  rw [Finset.sum_range_add]
  congr 1
  have hrev := Finset.sum_range_reflect (fun j => g ((Q₁ - M) + j)) M
  rw [← hrev]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkM : k < M := Finset.mem_range.mp hk
  congr 1
  omega

/-- The exact variational calibrated bipartite density `F(N₁, N₂)` for block
binomial multiplicities `N₁ = C(k₁, ρ)` and `N₂ = C(k₂, ρ)`.
Note that the closed-form rational coefficient `(2 N₁ N₂ - N₁ - N₂) / (N₁ (N₁ N₂ - 1))`
evaluates identically to `1 / N₁` when `N₂ = 1` and `N₁ ≥ 2`, and to `2 / (N₁ + 1)`
when `N₁ = N₂ ≥ 2`. -/
noncomputable def calibratedDensity (N₁ N₂ : ℕ) : ℝ :=
  if N₁ ≤ 1 ∨ N₂ = 0 ∨ N₁ < N₂ then 1
  else
    let t₀ : ℝ := ((N₂ : ℝ) / (N₁ : ℝ)) ^ ((1 : ℝ) / ((N₁ - 1 : ℕ) : ℝ))
    (1 - t₀) + t₀ * ((2 * (N₁ : ℝ) * (N₂ : ℝ) - (N₁ : ℝ) - (N₂ : ℝ)) /
      ((N₁ : ℝ) * ((N₁ : ℝ) * (N₂ : ℝ) - 1)))

/-- When `N₁ = N₂ = N ≥ 1`, `calibratedDensity N N = 2 / (N + 1)`, recovering
Gao, Kuang, Pikhurko, and Wang (`arXiv:2608.23967v1`, Theorem 1.1 & Proposition 5.1). -/
lemma calibratedDensity_diag {N : ℕ} (hN : 1 ≤ N) :
    calibratedDensity N N = 2 / ((N : ℝ) + 1) := by
  unfold calibratedDensity
  rcases eq_or_lt_of_le hN with rfl | hN2
  · norm_num
  · have hcond : ¬ (N ≤ 1 ∨ N = 0 ∨ N < N) := by omega
    simp only [hcond, ↓reduceIte]
    have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hNR_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast hN2
    rw [div_self (ne_of_gt hNR_pos), Real.one_rpow, sub_self, zero_add, one_mul,
      div_eq_div_iff (by nlinarith) (by linarith)]
    ring

/-- When `N₂ = 1` and `N₁ ≥ 2`, `calibratedDensity N₁ 1` simplifies to
`1 - ((N₁ - 1) / N₁) * (1 / N₁)^(1 / (N₁ - 1))`. -/
lemma calibratedDensity_one_right {N₁ : ℕ} (hN₁ : 2 ≤ N₁) :
    calibratedDensity N₁ 1 =
      1 - (((N₁ - 1 : ℕ) : ℝ) / (N₁ : ℝ)) *
        ((1 : ℝ) / (N₁ : ℝ)) ^ ((1 : ℝ) / ((N₁ - 1 : ℕ) : ℝ)) := by
  unfold calibratedDensity
  have hcond : ¬ (N₁ ≤ 1 ∨ (1 : ℕ) = 0 ∨ N₁ < 1) := by omega
  simp only [hcond, ↓reduceIte]
  push_cast
  have hNR : (2 : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast hN₁
  have hsub : ((N₁ - 1 : ℕ) : ℝ) = (N₁ : ℝ) - 1 := (by rw [Nat.cast_sub (by omega : 1 ≤ N₁), Nat.cast_one] : ((N₁ - 1 : ℕ) : ℝ) = (N₁ : ℝ) - 1)
  rw [hsub]
  have hne1 : (N₁ : ℝ) ≠ 0 := by linarith
  have hne2 : (N₁ : ℝ) - 1 ≠ 0 := by linarith
  have hfrac : (2 * (N₁ : ℝ) - (N₁ : ℝ) - 1) / ((N₁ : ℝ) * ((N₁ : ℝ) * 1 - 1)) = 1 / (N₁ : ℝ) := by
    rw [mul_one, div_eq_div_iff (mul_ne_zero hne1 hne2) hne1]
    ring
  rw [mul_one, hfrac]
  field_simp [hne1]
  ring

private lemma calibratedDensity_variational_alg {N₁ N₂ s : ℝ}
    (hN₁ : 2 ≤ N₁) (hN₂ : 2 ≤ N₂) :
    1 - s + s / ((N₁ - 1) / (N₂ - 1) * N₂ + 1) +
      ((N₁ - 1) / (N₂ - 1)) / (N₁ + (N₁ - 1) / (N₂ - 1)) * (N₂ / N₁ * s) =
    1 - s + s * ((2 * N₁ * N₂ - N₁ - N₂) / (N₁ * (N₁ * N₂ - 1))) := by
  have hne1 : N₂ - 1 ≠ 0 := by linarith
  have hne4 : N₁ ≠ 0 := by linarith
  have hne5 : N₁ * N₂ - 1 ≠ 0 := by nlinarith
  have hq_pos : 0 < (N₁ - 1) / (N₂ - 1) := div_pos (by linarith) (by linarith)
  have hne2 : (N₁ - 1) / (N₂ - 1) * N₂ + 1 ≠ 0 := by nlinarith
  have hne3 : N₁ + (N₁ - 1) / (N₂ - 1) ≠ 0 := by linarith
  have ha : 1 / ((N₁ - 1) / (N₂ - 1) * N₂ + 1) = (N₂ - 1) / (N₁ * N₂ - 1) := by
    rw [div_eq_div_iff hne2 hne5]
    field_simp [hne1]
    ring
  have hb : ((N₁ - 1) / (N₂ - 1)) / (N₁ + (N₁ - 1) / (N₂ - 1)) * (N₂ / N₁) =
      (N₁ - 1) * N₂ / (N₁ * (N₁ * N₂ - 1)) := by
    rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hne3 hne4) (mul_ne_zero hne4 hne5)]
    field_simp [hne1]
    ring
  have hc : (N₂ - 1) / (N₁ * N₂ - 1) + (N₁ - 1) * N₂ / (N₁ * (N₁ * N₂ - 1)) =
      (2 * N₁ * N₂ - N₁ - N₂) / (N₁ * (N₁ * N₂ - 1)) := by
    rw [div_add_div _ _ hne5 (mul_ne_zero hne4 hne5),
      div_eq_div_iff (mul_ne_zero hne5 (mul_ne_zero hne4 hne5)) (mul_ne_zero hne4 hne5)]
    ring
  calc 1 - s + s / ((N₁ - 1) / (N₂ - 1) * N₂ + 1) +
        ((N₁ - 1) / (N₂ - 1)) / (N₁ + (N₁ - 1) / (N₂ - 1)) * (N₂ / N₁ * s)
      = 1 - s + s * (1 / ((N₁ - 1) / (N₂ - 1) * N₂ + 1) +
          ((N₁ - 1) / (N₂ - 1)) / (N₁ + (N₁ - 1) / (N₂ - 1)) * (N₂ / N₁)) := by ring
    _ = 1 - s + s * ((2 * N₁ * N₂ - N₁ - N₂) / (N₁ * (N₁ * N₂ - 1))) := by
        rw [ha, hb, hc]

/-- Master non-recursive finite upper bound: for **all** `n ≥ r + ρ` and **all**
block sizes `ρ ≤ k₂ ≤ k₁ ≤ r` with `k₁ + k₂ ≤ r + ρ`,
`T(n, r + ρ, r) / C(n, r) ≤ calibratedDensity (C(k₁, ρ)) (C(k₂, ρ))`. -/
theorem turanRatio_le_calibratedDensity {n r k₁ k₂ ρ : ℕ}
    (hn : r + ρ ≤ n) (hk₂ : ρ ≤ k₂) (hk₂₁ : k₂ ≤ k₁) (hk₁r : k₁ ≤ r)
    (hsum : k₁ + k₂ ≤ r + ρ) :
    turanRatio n (r + ρ) r ≤ calibratedDensity (k₁.choose ρ) (k₂.choose ρ) := by
  let N₁ := k₁.choose ρ
  let N₂ := k₂.choose ρ
  have hk₁ : ρ ≤ k₁ := le_trans hk₂ hk₂₁
  have hk₂r : k₂ ≤ r := le_trans hk₂₁ hk₁r
  have hN₂_pos : 0 < N₂ := Nat.choose_pos hk₂
  have hN₂₁ : N₂ ≤ N₁ := Nat.choose_le_choose ρ hk₂₁
  by_cases hN₁_le1 : N₁ ≤ 1
  · have hcd : calibratedDensity N₁ N₂ = 1 := by
      unfold calibratedDensity
      have hcond1 : N₁ ≤ 1 ∨ N₂ = 0 ∨ N₁ < N₂ := Or.inl hN₁_le1
      simp only [hcond1, ↓reduceIte]
    rw [hcd]
    exact turanRatio_le_one (by omega) (by omega)
  have hN₁_ge2 : 2 ≤ N₁ := by omega
  have hcond : ¬ (N₁ ≤ 1 ∨ N₂ = 0 ∨ N₁ < N₂) := by omega
  have hN₁R_pos : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast (by omega : 0 < N₁)
  have hN₂R_pos : (0 : ℝ) < (N₂ : ℝ) := by exact_mod_cast hN₂_pos
  have hN₁m1_pos : (0 : ℝ) < ((N₁ - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < N₁ - 1)
  let t₀ : ℝ := ((N₂ : ℝ) / (N₁ : ℝ)) ^ ((1 : ℝ) / ((N₁ - 1 : ℕ) : ℝ))
  have hratio_pos : 0 < (N₂ : ℝ) / (N₁ : ℝ) := div_pos hN₂R_pos hN₁R_pos
  have hratio_le1 : (N₂ : ℝ) / (N₁ : ℝ) ≤ 1 :=
    (div_le_one hN₁R_pos).mpr (by exact_mod_cast hN₂₁)
  have ht₀_pos : 0 < t₀ := Real.rpow_pos_of_pos hratio_pos _
  have ht₀_le1 : t₀ ≤ 1 :=
    Real.rpow_le_one (le_of_lt hratio_pos) hratio_le1 (by positivity)
  have ht₀_pow_m1 : t₀ ^ (N₁ - 1) = (N₂ : ℝ) / (N₁ : ℝ) := by
    dsimp only [t₀]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hratio_pos),
      one_div_mul_cancel (ne_of_gt hN₁m1_pos), Real.rpow_one]
  have ht₀_pow : t₀ ^ N₁ = ((N₂ : ℝ) / (N₁ : ℝ)) * t₀ := by
    have hsplit_N₁ : N₁ = (N₁ - 1) + 1 := by omega
    conv_lhs => rw [hsplit_N₁]
    rw [pow_succ, ht₀_pow_m1]
  apply le_of_forall_pos_le_add
  intro ε hε
  let M : ℕ := Nat.ceil (((N₁ + 1 : ℕ) : ℝ) / ε) + 1
  have hM_pos : 0 < M := by omega
  have hMR_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have herr_le : ((N₁ + 1 : ℕ) : ℝ) / (M : ℝ) ≤ ε := by
    rw [div_le_iff₀ hMR_pos]
    have h1 : ((N₁ + 1 : ℕ) : ℝ) / ε ≤ (Nat.ceil (((N₁ + 1 : ℕ) : ℝ) / ε) : ℝ) :=
      Nat.le_ceil _
    have h2 : (Nat.ceil (((N₁ + 1 : ℕ) : ℝ) / ε) : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast Nat.le_succ _
    have := mul_le_mul_of_nonneg_right (h1.trans h2) (le_of_lt hε)
    rw [div_mul_cancel₀ _ (ne_of_gt hε)] at this
    linarith
  let Q₁ : ℕ := Nat.ceil ((M : ℝ) / t₀)
  have hM_le_div : (M : ℝ) ≤ (M : ℝ) / t₀ := by
    rw [le_div_iff₀ ht₀_pos]
    calc (M : ℝ) * t₀ ≤ (M : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left ht₀_le1 (le_of_lt hMR_pos)
      _ = (M : ℝ) := mul_one _
  have hM_le_Q₁ : M ≤ Q₁ := by
    have : (M : ℝ) ≤ (Q₁ : ℝ) := hM_le_div.trans (Nat.le_ceil _)
    exact_mod_cast this
  have hQ₁_pos : 0 < Q₁ := lt_of_lt_of_le hM_pos hM_le_Q₁
  have hQ₁R_pos : (0 : ℝ) < (Q₁ : ℝ) := by exact_mod_cast hQ₁_pos
  have hMQ_le_t₀ : (M : ℝ) / (Q₁ : ℝ) ≤ t₀ := by
    rw [div_le_iff₀ hQ₁R_pos]
    have : (M : ℝ) / t₀ * t₀ ≤ (Q₁ : ℝ) * t₀ :=
      mul_le_mul_of_nonneg_right (Nat.le_ceil ((M : ℝ) / t₀)) (le_of_lt ht₀_pos)
    rw [div_mul_cancel₀ _ (ne_of_gt ht₀_pos)] at this
    linarith
  have h1_sub_MQ : 1 - (M : ℝ) / (Q₁ : ℝ) ≤ (1 - t₀) + 1 / (M : ℝ) := by
    have hlt : (Q₁ : ℝ) < (M : ℝ) / t₀ + 1 := Nat.ceil_lt_add_one (by positivity)
    have hMQ_gt : (M : ℝ) / ((M : ℝ) / t₀ + 1) ≤ (M : ℝ) / (Q₁ : ℝ) :=
      div_le_div_of_nonneg_left (le_of_lt hMR_pos) hQ₁R_pos (le_of_lt hlt)
    have hsimp : 1 - (M : ℝ) / ((M : ℝ) / t₀ + 1) ≤ (1 - t₀) + 1 / (M : ℝ) := by
      have hden_pos : 0 < (M : ℝ) + t₀ := by positivity
      have heq : (M : ℝ) / ((M : ℝ) / t₀ + 1) = ((M : ℝ) * t₀) / ((M : ℝ) + t₀) := by
        field_simp [ne_of_gt ht₀_pos, ne_of_gt hden_pos]
      rw [heq]
      rw [sub_le_iff_le_add]
      -- Need 1 ≤ (1 - t₀) + 1 / M + M * t₀ / (M + t₀), i.e., t₀ - M*t₀/(M+t₀) ≤ 1/M, i.e., t₀^2/(M+t₀) ≤ 1/M!
      have hdiff : t₀ - ((M : ℝ) * t₀) / ((M : ℝ) + t₀) = (t₀ * t₀) / ((M : ℝ) + t₀) := by
        field_simp [ne_of_gt hden_pos]; ring
      have hsq_le : (t₀ * t₀) / ((M : ℝ) + t₀) ≤ 1 / (M : ℝ) := by
        rw [div_le_div_iff₀ hden_pos hMR_pos]
        have ht₀_sq : t₀ * t₀ ≤ 1 := by nlinarith
        nlinarith
      linarith
    linarith
  by_cases hN₂_eq1 : N₂ = 1
  · -- Case N₂ = 1: step profile y(i) = 0 for i < Q₁ - M, y(i) = 1 for i ≥ Q₁ - M
    let y : ℕ → ℝ := fun i => if i < Q₁ - M then 0 else 1
    have hy_mono : Monotone y := by
      intro a b hab
      dsimp only [y]
      by_cases hb : b < Q₁ - M
      · have ha : a < Q₁ - M := lt_of_le_of_lt hab hb
        simp only [ha, hb, ↓reduceIte, le_refl]
      · by_cases ha : a < Q₁ - M
        · simp only [ha, hb, ↓reduceIte]; norm_num
        · simp only [ha, hb, ↓reduceIte, le_refl]
    have hy_nn : ∀ i < Q₁, 0 ≤ y i := by
      intro i _; dsimp only [y]; split_ifs <;> norm_num
    have hy_le1 : ∀ i < Q₁, y i ≤ 1 := by
      intro i _; dsimp only [y]; split_ifs <;> norm_num
    have hprof := turanRatio_le_continuous_profile hn hk₁ hk₁r hk₂ hk₂r hsum hQ₁_pos
      hy_mono hy_nn hy_le1
    dsimp only at hprof
    have hsum1 :
        (∑ i : Fin Q₁, (1 - y i.1) ^ N₂) / (Q₁ : ℝ) = 1 - (M : ℝ) / (Q₁ : ℝ) := by
      rw [sum_fin_split_suffix hM_le_Q₁ (fun i => (1 - y i) ^ N₂)]
      have hp1 : ∀ i ∈ Finset.range (Q₁ - M), (1 - y i) ^ N₂ = 1 := by
        intro i hi
        have hlt : i < Q₁ - M := Finset.mem_range.mp hi
        simp [y, hlt]
      have hp2 : ∀ k ∈ Finset.range M, (1 - y (Q₁ - 1 - k)) ^ N₂ = 0 := by
        intro k hk
        have hkM : k < M := Finset.mem_range.mp hk
        have hnot : ¬ (Q₁ - 1 - k < Q₁ - M) := by omega
        simp [y, hnot, hN₂_eq1]
      rw [Finset.sum_congr rfl hp1, Finset.sum_congr rfl hp2,
        Finset.sum_const_zero, add_zero, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one, Nat.cast_sub hM_le_Q₁, sub_div,
        div_self (ne_of_gt hQ₁R_pos)]
    have hsum2 :
        (∑ i : Fin Q₁,
          y i.1 * ((((Q₁ - i.1 : ℕ) : ℝ) / (Q₁ : ℝ)) ^ N₁ -
            (((Q₁ - 1 - i.1 : ℕ) : ℝ) / (Q₁ : ℝ)) ^ N₁)) =
        ((M : ℝ) / (Q₁ : ℝ)) ^ N₁ := by
      rw [sum_fin_split_suffix hM_le_Q₁ (fun i =>
        y i * ((((Q₁ - i : ℕ) : ℝ) / (Q₁ : ℝ)) ^ N₁ -
          (((Q₁ - 1 - i : ℕ) : ℝ) / (Q₁ : ℝ)) ^ N₁))]
      have hp1 : ∀ i ∈ Finset.range (Q₁ - M),
          y i * ((((Q₁ - i : ℕ) : ℝ) / (Q₁ : ℝ)) ^ N₁ -
            (((Q₁ - 1 - i : ℕ) : ℝ) / (Q₁ : ℝ)) ^ N₁) = 0 := by
        intro i hi
        have hlt : i < Q₁ - M := Finset.mem_range.mp hi
        simp [y, hlt]
      have hp2 : ∀ k ∈ Finset.range M,
          y (Q₁ - 1 - k) * ((((Q₁ - (Q₁ - 1 - k) : ℕ) : ℝ) / (Q₁ : ℝ)) ^ N₁ -
            (((Q₁ - 1 - (Q₁ - 1 - k) : ℕ) : ℝ) / (Q₁ : ℝ)) ^ N₁) =
          ((((k + 1 : ℕ) : ℝ) / (Q₁ : ℝ)) ^ N₁ - (((k : ℕ) : ℝ) / (Q₁ : ℝ)) ^ N₁) := by
        intro k hk
        have hkM : k < M := Finset.mem_range.mp hk
        have hnot : ¬ (Q₁ - 1 - k < Q₁ - M) := by omega
        have hc1 : Q₁ - (Q₁ - 1 - k) = k + 1 := by omega
        have hc2 : Q₁ - 1 - (Q₁ - 1 - k) = k := by omega
        simp [y, hnot, hc1, hc2]
      rw [Finset.sum_congr rfl hp1, Finset.sum_const_zero, zero_add,
        Finset.sum_congr rfl hp2]
      have htele := Finset.sum_range_sub
        (fun k : ℕ => (((k : ℕ) : ℝ) / (Q₁ : ℝ)) ^ N₁) M
      rw [htele, Nat.cast_zero, zero_div, zero_pow (by omega : N₁ ≠ 0), sub_zero]
    have hMQ_pow : ((M : ℝ) / (Q₁ : ℝ)) ^ N₁ ≤ t₀ ^ N₁ :=
      pow_le_pow_left₀ (by positivity) hMQ_le_t₀ N₁
    have hcd_eq : calibratedDensity N₁ N₂ = (1 - t₀) + t₀ ^ N₁ := by
      have h1 : calibratedDensity N₁ 1 =
          1 - (((N₁ - 1 : ℕ) : ℝ) / (N₁ : ℝ)) *
            ((1 : ℝ) / (N₁ : ℝ)) ^ ((1 : ℝ) / ((N₁ - 1 : ℕ) : ℝ)) :=
        calibratedDensity_one_right hN₁_ge2
      dsimp only [t₀] at ht₀_pow ⊢
      rw [hN₂_eq1, Nat.cast_one] at ht₀_pow ⊢
      rw [h1, ht₀_pow]
      have hsub : ((N₁ - 1 : ℕ) : ℝ) = (N₁ : ℝ) - 1 := (by rw [Nat.cast_sub (by omega : 1 ≤ N₁), Nat.cast_one] : ((N₁ - 1 : ℕ) : ℝ) = (N₁ : ℝ) - 1)
      rw [hsub]
      have hne : (N₁ : ℝ) ≠ 0 := ne_of_gt hN₁R_pos
      field_simp [hne]
      ring
    have h1M_le_err : 1 / (M : ℝ) ≤ ε := by
      have : (1 : ℝ) / (M : ℝ) ≤ ((N₁ + 1 : ℕ) : ℝ) / (M : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast (by omega : 1 ≤ N₁ + 1)) (le_of_lt hMR_pos)
      exact this.trans herr_le
    linarith [hprof, hsum1, hsum2, h1_sub_MQ, hMQ_pow, hcd_eq, h1M_le_err]
  · -- Case N₂ ≥ 2: power-law profile y(i) = 1 - ((Q₁ - 1 - i) / M) ^ q on [Q₁ - M, Q₁)
    have hN₂_ge2 : 2 ≤ N₂ := by omega
    have hN₂m1_pos : (0 : ℝ) < ((N₂ - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < N₂ - 1)
    let q : ℝ := ((N₁ - 1 : ℕ) : ℝ) / ((N₂ - 1 : ℕ) : ℝ)
    have hq_pos : 0 < q := div_pos hN₁m1_pos hN₂m1_pos
    let y : ℕ → ℝ := fun i =>
      if i < Q₁ - M then 0
      else if Q₁ ≤ i then 1
      else 1 - (((Q₁ - 1 - i : ℕ) : ℝ) / (M : ℝ)) ^ q
    have hy_mono : Monotone y := by
      intro a b hab
      dsimp only [y]
      by_cases ha1 : a < Q₁ - M
      · simp only [ha1, ↓reduceIte]
        by_cases hb1 : b < Q₁ - M
        · simp only [hb1, ↓reduceIte, le_refl]
        · simp only [hb1, ↓reduceIte]
          by_cases hb2 : Q₁ ≤ b
          · simp only [hb2, ↓reduceIte]; norm_num
          · simp only [hb2, ↓reduceIte]
            have hle : ((Q₁ - 1 - b : ℕ) : ℝ) / (M : ℝ) ≤ 1 := by
              rw [div_le_one hMR_pos]
              exact_mod_cast (by omega : Q₁ - 1 - b ≤ M)
            have hrp : (((Q₁ - 1 - b : ℕ) : ℝ) / (M : ℝ)) ^ q ≤ 1 :=
              Real.rpow_le_one (by positivity) hle (le_of_lt hq_pos)
            linarith
      · simp only [ha1, ↓reduceIte]
        have hb1 : ¬ (b < Q₁ - M) := by omega
        simp only [hb1, ↓reduceIte]
        by_cases hb2 : Q₁ ≤ b
        · simp only [hb2, ↓reduceIte]
          by_cases ha2 : Q₁ ≤ a
          · simp only [ha2, ↓reduceIte, le_refl]
          · simp only [ha2, ↓reduceIte]
            have hrp_nn : 0 ≤ (((Q₁ - 1 - a : ℕ) : ℝ) / (M : ℝ)) ^ q :=
              Real.rpow_nonneg (by positivity) q
            linarith
        · have ha2 : ¬ (Q₁ ≤ a) := by omega
          simp only [ha2, hb2, ↓reduceIte]
          have hrev_le : ((Q₁ - 1 - b : ℕ) : ℝ) / (M : ℝ) ≤
              ((Q₁ - 1 - a : ℕ) : ℝ) / (M : ℝ) := by
            apply div_le_div_of_nonneg_right _ (le_of_lt hMR_pos)
            exact_mod_cast (by omega : Q₁ - 1 - b ≤ Q₁ - 1 - a)
          have hrp_le := Real.rpow_le_rpow (by positivity) hrev_le (le_of_lt hq_pos)
          linarith
    have hy_nn : ∀ i < Q₁, 0 ≤ y i := by
      intro i _
      have := hy_mono (Nat.zero_le i)
      have hy0 : 0 ≤ y 0 := by
        dsimp only [y]
        split_ifs with h1 h2
        · norm_num
        · omega
        · have hle : ((Q₁ - 1 - 0 : ℕ) : ℝ) / (M : ℝ) ≤ 1 := by
            rw [div_le_one hMR_pos]; exact_mod_cast (by omega : Q₁ - 1 - 0 ≤ M)
          linarith [Real.rpow_le_one (by positivity) hle (le_of_lt hq_pos)]
      exact hy0.trans this
    have hy_le1 : ∀ i < Q₁, y i ≤ 1 := by
      intro i hi
      dsimp only [y]
      split_ifs with h1 h2
      · norm_num
      · omega
      · linarith [Real.rpow_nonneg (by positivity : 0 ≤ ((Q₁ - 1 - i : ℕ) : ℝ) / (M : ℝ)) q]
    have hprof := turanRatio_le_continuous_profile hn hk₁ hk₁r hk₂ hk₂r hsum hQ₁_pos
      hy_mono hy_nn hy_le1
    dsimp only at hprof
    have hsum1 :
        (∑ i : Fin Q₁, (1 - y i.1) ^ N₂) / (Q₁ : ℝ) ≤
        (1 - t₀) + t₀ / (q * (N₂ : ℝ) + 1) + 1 / (M : ℝ) := by
      rw [sum_fin_split_suffix hM_le_Q₁ (fun i => (1 - y i) ^ N₂)]
      have hp1 : ∀ i ∈ Finset.range (Q₁ - M), (1 - y i) ^ N₂ = 1 := by
        intro i hi
        have hlt : i < Q₁ - M := Finset.mem_range.mp hi
        simp [y, hlt]
      have hp2 : ∀ k ∈ Finset.range M,
          (1 - y (Q₁ - 1 - k)) ^ N₂ = (((k : ℝ) / (M : ℝ)) ^ (q * (N₂ : ℝ))) := by
        intro k hk
        have hkM : k < M := Finset.mem_range.mp hk
        have hnot1 : ¬ (Q₁ - 1 - k < Q₁ - M) := by omega
        have hnot2 : ¬ (Q₁ ≤ Q₁ - 1 - k) := by omega
        have hc : Q₁ - 1 - (Q₁ - 1 - k) = k := by omega
        dsimp only [y]
        simp only [hnot1, hnot2, ↓reduceIte]
        rw [hc, sub_sub_cancel,
          ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      rw [Finset.sum_congr rfl hp1, Finset.sum_congr rfl hp2,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, add_div]
      have hpart1 : ((Q₁ - M : ℕ) : ℝ) / (Q₁ : ℝ) = 1 - (M : ℝ) / (Q₁ : ℝ) := by
        rw [Nat.cast_sub hM_le_Q₁, sub_div, div_self (ne_of_gt hQ₁R_pos)]
      have hpart2 :
          (∑ k ∈ Finset.range M, (((k : ℝ) / (M : ℝ)) ^ (q * (N₂ : ℝ)))) / (Q₁ : ℝ) ≤
          t₀ * (1 / (q * (N₂ : ℝ) + 1)) := by
        have hrew :
            (∑ k ∈ Finset.range M, (((k : ℝ) / (M : ℝ)) ^ (q * (N₂ : ℝ)))) / (Q₁ : ℝ) =
            ((M : ℝ) / (Q₁ : ℝ)) *
              ((∑ k ∈ Finset.range M, (((k : ℝ) / (M : ℝ)) ^ (q * (N₂ : ℝ)))) / (M : ℝ)) := by
          field_simp [ne_of_gt hMR_pos, ne_of_gt hQ₁R_pos]
        rw [hrew]
        have hriem := (rpow_riemann_bounds (by positivity : 0 < q * (N₂ : ℝ)) hM_pos).1
        exact mul_le_mul hMQ_le_t₀ hriem (by positivity) (le_of_lt ht₀_pos)
      rw [hpart1]
      rw [mul_one_div] at hpart2
      linarith [h1_sub_MQ, hpart2]
    have hsum2 :
        (∑ i : Fin Q₁,
          y i.1 * ((((Q₁ - i.1 : ℕ) : ℝ) / (Q₁ : ℝ)) ^ N₁ -
            (((Q₁ - 1 - i.1 : ℕ) : ℝ) / (Q₁ : ℝ)) ^ N₁)) ≤
        (q / ((N₁ : ℝ) + q)) * t₀ ^ N₁ + (N₁ : ℝ) / (M : ℝ) := by
      rw [sum_fin_split_suffix hM_le_Q₁ (fun i =>
        y i * ((((Q₁ - i : ℕ) : ℝ) / (Q₁ : ℝ)) ^ N₁ -
          (((Q₁ - 1 - i : ℕ) : ℝ) / (Q₁ : ℝ)) ^ N₁))]
      have hp1 : ∀ i ∈ Finset.range (Q₁ - M),
          y i * ((((Q₁ - i : ℕ) : ℝ) / (Q₁ : ℝ)) ^ N₁ -
            (((Q₁ - 1 - i : ℕ) : ℝ) / (Q₁ : ℝ)) ^ N₁) = 0 := by
        intro i hi
        have hlt : i < Q₁ - M := Finset.mem_range.mp hi
        simp [y, hlt]
      have hp2 : ∀ k ∈ Finset.range M,
          y (Q₁ - 1 - k) * ((((Q₁ - (Q₁ - 1 - k) : ℕ) : ℝ) / (Q₁ : ℝ)) ^ N₁ -
            (((Q₁ - 1 - (Q₁ - 1 - k) : ℕ) : ℝ) / (Q₁ : ℝ)) ^ N₁) =
          ((((k + 1 : ℕ) : ℝ) / (Q₁ : ℝ)) ^ N₁ - (((k : ℕ) : ℝ) / (Q₁ : ℝ)) ^ N₁) -
            (((k : ℝ) / (M : ℝ)) ^ q) *
              ((((k + 1 : ℕ) : ℝ) / (Q₁ : ℝ)) ^ N₁ - (((k : ℕ) : ℝ) / (Q₁ : ℝ)) ^ N₁) := by
        intro k hk
        have hkM : k < M := Finset.mem_range.mp hk
        have hnot1 : ¬ (Q₁ - 1 - k < Q₁ - M) := by omega
        have hnot2 : ¬ (Q₁ ≤ Q₁ - 1 - k) := by omega
        have hc1 : Q₁ - (Q₁ - 1 - k) = k + 1 := by omega
        have hc2 : Q₁ - 1 - (Q₁ - 1 - k) = k := by omega
        dsimp only [y]
        simp only [hnot1, hnot2, ↓reduceIte]
        rw [hc1, hc2, sub_mul, one_mul]
      rw [Finset.sum_congr rfl hp1, Finset.sum_const_zero, zero_add,
        Finset.sum_congr rfl hp2, Finset.sum_sub_distrib]
      have htele :
          (∑ k ∈ Finset.range M,
            ((((k + 1 : ℕ) : ℝ) / (Q₁ : ℝ)) ^ N₁ - (((k : ℕ) : ℝ) / (Q₁ : ℝ)) ^ N₁)) =
          ((M : ℝ) / (Q₁ : ℝ)) ^ N₁ := by
        rw [Finset.sum_range_sub (fun k : ℕ => (((k : ℕ) : ℝ) / (Q₁ : ℝ)) ^ N₁) M,
          Nat.cast_zero, zero_div, zero_pow (by omega : N₁ ≠ 0), sub_zero]
      have hsub_lb :
          (N₁ : ℝ) * ((M : ℝ) / (Q₁ : ℝ)) ^ N₁ *
            (1 / ((N₁ : ℝ) + q) - 1 / (M : ℝ)) ≤
          ∑ k ∈ Finset.range M,
            (((k : ℝ) / (M : ℝ)) ^ q) *
              ((((k + 1 : ℕ) : ℝ) / (Q₁ : ℝ)) ^ N₁ - (((k : ℕ) : ℝ) / (Q₁ : ℝ)) ^ N₁) := by
        have hterm_lb : ∀ k ∈ Finset.range M,
            ((N₁ : ℝ) * ((M : ℝ) / (Q₁ : ℝ)) ^ N₁ * (1 / (M : ℝ))) *
              (((k : ℝ) / (M : ℝ)) ^ (q + ((N₁ - 1 : ℕ) : ℝ))) ≤
            (((k : ℝ) / (M : ℝ)) ^ q) *
              ((((k + 1 : ℕ) : ℝ) / (Q₁ : ℝ)) ^ N₁ - (((k : ℕ) : ℝ) / (Q₁ : ℝ)) ^ N₁) := by
          intro k _
          have hderiv := pow_step_ge_deriv (a := (k : ℝ) / (Q₁ : ℝ))
            (b := ((k + 1 : ℕ) : ℝ) / (Q₁ : ℝ)) (by positivity)
            (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (le_of_lt hQ₁R_pos))
            N₁ (by omega)
          have hstep_diff : ((k + 1 : ℕ) : ℝ) / (Q₁ : ℝ) - (k : ℝ) / (Q₁ : ℝ) =
              1 / (Q₁ : ℝ) := by
            push_cast; ring
          rw [hstep_diff] at hderiv
          have hmul := mul_le_mul_of_nonneg_left hderiv
            (Real.rpow_nonneg (by positivity : 0 ≤ (k : ℝ) / (M : ℝ)) q)
          refine le_trans ?_ hmul
          apply le_of_eq
          have hrew_k : ((k : ℝ) / (Q₁ : ℝ)) ^ (N₁ - 1) =
              ((M : ℝ) / (Q₁ : ℝ)) ^ (N₁ - 1) * (((k : ℝ) / (M : ℝ)) ^ (N₁ - 1)) := by
            rw [← mul_pow]
            congr 1
            field_simp [ne_of_gt hMR_pos, ne_of_gt hQ₁R_pos]
          rw [hrew_k, Real.rpow_add' (by positivity) (by positivity),
            Real.rpow_natCast]
          have hsplit_pow : ((M : ℝ) / (Q₁ : ℝ)) ^ N₁ =
              ((M : ℝ) / (Q₁ : ℝ)) ^ (N₁ - 1) * ((M : ℝ) / (Q₁ : ℝ)) := by
            have : N₁ = (N₁ - 1) + 1 := by omega
            conv_lhs => rw [this]
            rw [pow_succ]
          rw [hsplit_pow]
          field_simp [ne_of_gt hMR_pos, ne_of_gt hQ₁R_pos]
        have hsum_lb := Finset.sum_le_sum hterm_lb
        rw [← Finset.mul_sum] at hsum_lb
        have hrew_sum :
            ((N₁ : ℝ) * ((M : ℝ) / (Q₁ : ℝ)) ^ N₁ * (1 / (M : ℝ))) *
              (∑ k ∈ Finset.range M, (((k : ℝ) / (M : ℝ)) ^ (q + ((N₁ - 1 : ℕ) : ℝ)))) =
            ((N₁ : ℝ) * ((M : ℝ) / (Q₁ : ℝ)) ^ N₁) *
              ((∑ k ∈ Finset.range M, (((k : ℝ) / (M : ℝ)) ^ (q + ((N₁ - 1 : ℕ) : ℝ)))) / (M : ℝ)) := by
          ring
        rw [hrew_sum] at hsum_lb
        have hγ_pos : 0 < q + ((N₁ - 1 : ℕ) : ℝ) := by positivity
        have hriem2 := (rpow_riemann_bounds hγ_pos hM_pos).2
        have hγ_add1 : q + ((N₁ - 1 : ℕ) : ℝ) + 1 = (N₁ : ℝ) + q := by
          have : ((N₁ - 1 : ℕ) : ℝ) = (N₁ : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ N₁), Nat.cast_one]
          rw [this]; ring
        rw [hγ_add1] at hriem2
        exact (mul_le_mul_of_nonneg_left hriem2 (by positivity)).trans hsum_lb
      rw [htele]
      have hMQ_le1 : ((M : ℝ) / (Q₁ : ℝ)) ^ N₁ ≤ 1 :=
        pow_le_one₀ (by positivity) (hMQ_le_t₀.trans ht₀_le1)
      have hMQ_pow : ((M : ℝ) / (Q₁ : ℝ)) ^ N₁ ≤ t₀ ^ N₁ :=
        pow_le_pow_left₀ (by positivity) hMQ_le_t₀ N₁
      have hcoeff_eq : 1 - (N₁ : ℝ) * (1 / ((N₁ : ℝ) + q)) = q / ((N₁ : ℝ) + q) := by
        have hne : (N₁ : ℝ) + q ≠ 0 := by positivity
        field_simp [hne]; ring
      have hmain :
          ((M : ℝ) / (Q₁ : ℝ)) ^ N₁ -
            (N₁ : ℝ) * ((M : ℝ) / (Q₁ : ℝ)) ^ N₁ * (1 / ((N₁ : ℝ) + q) - 1 / (M : ℝ)) =
          (q / ((N₁ : ℝ) + q)) * ((M : ℝ) / (Q₁ : ℝ)) ^ N₁ +
            ((N₁ : ℝ) / (M : ℝ)) * ((M : ℝ) / (Q₁ : ℝ)) ^ N₁ := by
        calc ((M : ℝ) / (Q₁ : ℝ)) ^ N₁ -
              (N₁ : ℝ) * ((M : ℝ) / (Q₁ : ℝ)) ^ N₁ * (1 / ((N₁ : ℝ) + q) - 1 / (M : ℝ))
            = (1 - (N₁ : ℝ) * (1 / ((N₁ : ℝ) + q))) * ((M : ℝ) / (Q₁ : ℝ)) ^ N₁ +
                ((N₁ : ℝ) / (M : ℝ)) * ((M : ℝ) / (Q₁ : ℝ)) ^ N₁ := by ring
          _ = _ := by rw [hcoeff_eq]
      have hpartA :
          (q / ((N₁ : ℝ) + q)) * ((M : ℝ) / (Q₁ : ℝ)) ^ N₁ ≤
          (q / ((N₁ : ℝ) + q)) * t₀ ^ N₁ :=
        mul_le_mul_of_nonneg_left hMQ_pow (by positivity)
      have hpartB :
          ((N₁ : ℝ) / (M : ℝ)) * ((M : ℝ) / (Q₁ : ℝ)) ^ N₁ ≤ (N₁ : ℝ) / (M : ℝ) := by
        calc ((N₁ : ℝ) / (M : ℝ)) * ((M : ℝ) / (Q₁ : ℝ)) ^ N₁
            ≤ ((N₁ : ℝ) / (M : ℝ)) * 1 :=
              mul_le_mul_of_nonneg_left hMQ_le1 (by positivity)
          _ = (N₁ : ℝ) / (M : ℝ) := mul_one _
      linarith [hsub_lb, hmain, hpartA, hpartB]
    have hcd_eq :
        calibratedDensity N₁ N₂ =
          (1 - t₀) + t₀ / (q * (N₂ : ℝ) + 1) + (q / ((N₁ : ℝ) + q)) * t₀ ^ N₁ := by
      unfold calibratedDensity
      simp only [hcond, ↓reduceIte]
      rw [ht₀_pow]
      dsimp only [q]
      have hsub1 : ((N₁ - 1 : ℕ) : ℝ) = (N₁ : ℝ) - 1 := (by rw [Nat.cast_sub (by omega : 1 ≤ N₁), Nat.cast_one] : ((N₁ - 1 : ℕ) : ℝ) = (N₁ : ℝ) - 1)
      have hsub2 : ((N₂ - 1 : ℕ) : ℝ) = (N₂ : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ N₂), Nat.cast_one]
      rw [hsub1, hsub2]
      have hNR1 : (2 : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast hN₁_ge2
      have hNR2 : (2 : ℝ) ≤ (N₂ : ℝ) := by exact_mod_cast hN₂_ge2
      dsimp only [t₀]
      rw [hsub1]
      exact (calibratedDensity_variational_alg hNR1 hNR2).symm
    have herr_sum : 1 / (M : ℝ) + (N₁ : ℝ) / (M : ℝ) ≤ ε := by
      have : 1 / (M : ℝ) + (N₁ : ℝ) / (M : ℝ) = ((N₁ + 1 : ℕ) : ℝ) / (M : ℝ) := by
        push_cast; ring
      rw [this]
      exact herr_le
    linarith [hprof, hsum1, hsum2, hcd_eq, herr_sum]

/-- Closed-form non-recursive upper bound on `T(n, r + ρ, r)` for all `n ≥ r + ρ`. -/
theorem turanNumber_le_calibratedDensity_mul_choose {n r k₁ k₂ ρ : ℕ}
    (hn : r + ρ ≤ n) (hk₂ : ρ ≤ k₂) (hk₂₁ : k₂ ≤ k₁) (hk₁r : k₁ ≤ r)
    (hsum : k₁ + k₂ ≤ r + ρ) :
    (turanNumber n (r + ρ) r : ℝ) ≤
      calibratedDensity (k₁.choose ρ) (k₂.choose ρ) * (n.choose r : ℝ) := by
  have hpos : (0 : ℝ) < (n.choose r : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : r ≤ n)
  exact (div_le_iff₀ hpos).mp
    (turanRatio_le_calibratedDensity hn hk₂ hk₂₁ hk₁r hsum)

/-- Closed-form non-recursive upper bound on the asymptotic Turán density
`t(r + ρ, r)` for all `ρ ≤ k₂ ≤ k₁ ≤ r` with `k₁ + k₂ ≤ r + ρ`. -/
theorem turanDensity_le_calibratedDensity {r k₁ k₂ ρ : ℕ}
    (hk₂ : ρ ≤ k₂) (hk₂₁ : k₂ ≤ k₁) (hk₁r : k₁ ≤ r)
    (hsum : k₁ + k₂ ≤ r + ρ) :
    turanDensity (r + ρ) r ≤ calibratedDensity (k₁.choose ρ) (k₂.choose ρ) :=
  turanDensity_le_of_eventually_le (by omega) (r + ρ) (fun _ hn =>
    turanRatio_le_calibratedDensity hn hk₂ hk₂₁ hk₁r hsum)

/-! ## Section 3: Logarithmic Master Bound and Finite Strict Improvements -/

/-- For `N₁ ≥ 2`, `calibratedDensity N₁ 1 ≤ (1 + log N₁) / N₁`. -/
lemma calibratedDensity_one_le {N₁ : ℕ} (hN₁ : 2 ≤ N₁) :
    calibratedDensity N₁ 1 ≤ (1 + Real.log (N₁ : ℝ)) / (N₁ : ℝ) := by
  rw [calibratedDensity_one_right hN₁]
  have hNR_ge2 : (2 : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast hN₁
  have hNR_pos : (0 : ℝ) < (N₁ : ℝ) := by linarith
  have hNm1_pos : (0 : ℝ) < ((N₁ - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < N₁ - 1)
  have hsub : ((N₁ - 1 : ℕ) : ℝ) = (N₁ : ℝ) - 1 := (by rw [Nat.cast_sub (by omega : 1 ≤ N₁), Nat.cast_one] : ((N₁ - 1 : ℕ) : ℝ) = (N₁ : ℝ) - 1)
  let x : ℝ := Real.log (N₁ : ℝ) / ((N₁ - 1 : ℕ) : ℝ)
  have hrpow_eq : ((1 : ℝ) / (N₁ : ℝ)) ^ ((1 : ℝ) / ((N₁ - 1 : ℕ) : ℝ)) =
      Real.exp (-x) := by
    rw [Real.rpow_def_of_pos (by positivity), Real.log_div one_ne_zero (ne_of_gt hNR_pos),
      Real.log_one, zero_sub]
    congr 1
    dsimp only [x]
    ring
  rw [hrpow_eq]
  have hexp : 1 - x ≤ Real.exp (-x) := by
    have := Real.add_one_le_exp (-x)
    linarith
  have hcoeff_nn : 0 ≤ ((N₁ - 1 : ℕ) : ℝ) / (N₁ : ℝ) := by positivity
  have hmul : (((N₁ - 1 : ℕ) : ℝ) / (N₁ : ℝ)) * (1 - x) ≤
      (((N₁ - 1 : ℕ) : ℝ) / (N₁ : ℝ)) * Real.exp (-x) :=
    mul_le_mul_of_nonneg_left hexp hcoeff_nn
  have hsimp : 1 - (((N₁ - 1 : ℕ) : ℝ) / (N₁ : ℝ)) * (1 - x) =
      (1 + Real.log (N₁ : ℝ)) / (N₁ : ℝ) := by
    dsimp only [x]
    have hne1 : (N₁ : ℝ) ≠ 0 := ne_of_gt hNR_pos
    have hne2 : ((N₁ - 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hNm1_pos
    field_simp [hne1, hne2]
    rw [hsub]
    ring
  linarith

/-- Universal logarithmic master upper bound: for **all** integers `1 ≤ N₂ ≤ N₁`
with `2 ≤ N₁`, `calibratedDensity N₁ N₂ < (2 + log (N₁ / N₂)) / N₁`. -/
theorem calibratedDensity_lt_two_add_log_div {N₁ N₂ : ℕ}
    (hN₂ : 1 ≤ N₂) (hN₂₁ : N₂ ≤ N₁) (hN₁ : 2 ≤ N₁) :
    calibratedDensity N₁ N₂ <
      (2 + Real.log ((N₁ : ℝ) / (N₂ : ℝ))) / (N₁ : ℝ) := by
  have hNR₁_ge2 : (2 : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast hN₁
  have hNR₂_ge1 : (1 : ℝ) ≤ (N₂ : ℝ) := by exact_mod_cast hN₂
  have hNR₁_pos : (0 : ℝ) < (N₁ : ℝ) := by linarith
  have hNR₂_pos : (0 : ℝ) < (N₂ : ℝ) := by linarith
  rcases eq_or_lt_of_le hN₂ with rfl | hN₂_gt1
  · calc calibratedDensity N₁ 1
        ≤ (1 + Real.log (N₁ : ℝ)) / (N₁ : ℝ) := calibratedDensity_one_le hN₁
      _ < (2 + Real.log ((N₁ : ℝ) / ((1 : ℕ) : ℝ))) / (N₁ : ℝ) := by
          rw [Nat.cast_one, div_one]
          exact div_lt_div_of_pos_right (by linarith) hNR₁_pos
  · have hN₂_ge2 : 2 ≤ N₂ := by omega
    have hNR₂_ge2 : (2 : ℝ) ≤ (N₂ : ℝ) := by exact_mod_cast hN₂_ge2
    unfold calibratedDensity
    have hcond : ¬ (N₁ ≤ 1 ∨ N₂ = 0 ∨ N₁ < N₂) := by omega
    simp only [hcond, ↓reduceIte]
    have hNm1_pos : (0 : ℝ) < ((N₁ - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < N₁ - 1)
    have hsub : ((N₁ - 1 : ℕ) : ℝ) = (N₁ : ℝ) - 1 := (by rw [Nat.cast_sub (by omega : 1 ≤ N₁), Nat.cast_one] : ((N₁ - 1 : ℕ) : ℝ) = (N₁ : ℝ) - 1)
    let x : ℝ := Real.log ((N₁ : ℝ) / (N₂ : ℝ)) / ((N₁ - 1 : ℕ) : ℝ)
    have hx_nn : 0 ≤ x := by
      apply div_nonneg _ (le_of_lt hNm1_pos)
      apply Real.log_nonneg
      rw [one_le_div hNR₂_pos]
      exact_mod_cast hN₂₁
    have ht₀_eq : ((N₂ : ℝ) / (N₁ : ℝ)) ^ ((1 : ℝ) / ((N₁ - 1 : ℕ) : ℝ)) =
        Real.exp (-x) := by
      rw [Real.rpow_def_of_pos (by positivity),
        Real.log_div (ne_of_gt hNR₂_pos) (ne_of_gt hNR₁_pos),
        ← neg_sub, ← Real.log_div (ne_of_gt hNR₁_pos) (ne_of_gt hNR₂_pos)]
      congr 1
      dsimp only [x]
      ring
    rw [ht₀_eq]
    let α : ℝ := (2 * (N₁ : ℝ) * (N₂ : ℝ) - (N₁ : ℝ) - (N₂ : ℝ)) /
      ((N₁ : ℝ) * ((N₁ : ℝ) * (N₂ : ℝ) - 1))
    have hden_pos : 0 < (N₁ : ℝ) * ((N₁ : ℝ) * (N₂ : ℝ) - 1) :=
      mul_pos hNR₁_pos (by nlinarith [hNR₁_ge2, hNR₂_ge2])
    have h1_sub_α_pos : 0 < 1 - α := by
      dsimp only [α]
      rw [sub_pos, div_lt_one hden_pos]
      have hmul : 2 * ((N₁ : ℝ) * (N₂ : ℝ)) ≤ (N₁ : ℝ) * ((N₁ : ℝ) * (N₂ : ℝ)) :=
        mul_le_mul_of_nonneg_right hNR₁_ge2 (mul_nonneg (le_of_lt hNR₁_pos) (le_of_lt hNR₂_pos))
      linarith
    have hα_gt : 1 / (N₁ : ℝ) < α := by
      dsimp only [α]
      rw [div_lt_div_iff₀ hNR₁_pos hden_pos]
      have hsq : (N₁ : ℝ) * (N₁ : ℝ) ≤ (N₁ : ℝ) * (N₁ : ℝ) * ((N₂ : ℝ) - 1) := by
        have : (1 : ℝ) ≤ (N₂ : ℝ) - 1 := by linarith
        simpa using mul_le_mul_of_nonneg_left this (mul_nonneg (le_of_lt hNR₁_pos) (le_of_lt hNR₁_pos))
      have hsq' : (N₁ : ℝ) * (N₁ : ℝ) ≤ (N₁ : ℝ) * ((N₁ : ℝ) * (N₂ : ℝ)) - (N₁ : ℝ) * (N₁ : ℝ) := by
        linarith [hsq, (by ring : (N₁ : ℝ) * (N₁ : ℝ) * ((N₂ : ℝ) - 1) = (N₁ : ℝ) * ((N₁ : ℝ) * (N₂ : ℝ)) - (N₁ : ℝ) * (N₁ : ℝ))]
      have hle_sq : (N₁ : ℝ) * (N₂ : ℝ) ≤ (N₁ : ℝ) * (N₁ : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hN₂₁) (le_of_lt hNR₁_pos)
      have hprod : (N₁ : ℝ) * (N₂ : ℝ) > (N₁ : ℝ) := by
        nlinarith [hNR₁_ge2, hNR₂_ge2]
      linarith [hsq', hle_sq, hprod,
        (by ring : (2 * (N₁ : ℝ) * (N₂ : ℝ) - (N₁ : ℝ) - (N₂ : ℝ)) * (N₁ : ℝ) =
          2 * (N₁ : ℝ) * ((N₁ : ℝ) * (N₂ : ℝ)) - (N₁ : ℝ) * (N₁ : ℝ) - (N₁ : ℝ) * (N₂ : ℝ)),
        (by ring : 1 * ((N₁ : ℝ) * ((N₁ : ℝ) * (N₂ : ℝ) - 1)) =
          (N₁ : ℝ) * ((N₁ : ℝ) * (N₂ : ℝ)) - (N₁ : ℝ))]
    have hα_lt : α < 2 / (N₁ : ℝ) := by
      dsimp only [α]
      rw [div_lt_div_iff₀ hden_pos hNR₁_pos]
      have hsq : 2 * (N₁ : ℝ) ≤ (N₁ : ℝ) * (N₁ : ℝ) :=
        mul_le_mul_of_nonneg_right hNR₁_ge2 (le_of_lt hNR₁_pos)
      have hprod : 0 < (N₁ : ℝ) * (N₂ : ℝ) := mul_pos hNR₁_pos hNR₂_pos
      linarith
    have hexp : 1 - x ≤ Real.exp (-x) := by
      have := Real.add_one_le_exp (-x)
      linarith
    have hstep1 : (1 - Real.exp (-x)) + Real.exp (-x) * α ≤ α + x * (1 - α) := by
      have : (1 - Real.exp (-x)) + Real.exp (-x) * α = 1 - Real.exp (-x) * (1 - α) := by ring
      rw [this]
      have hmul := mul_le_mul_of_nonneg_right hexp (le_of_lt h1_sub_α_pos)
      linarith
    have hstep2 : x * (1 - α) ≤ x * (((N₁ : ℝ) - 1) / (N₁ : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ hx_nn
      have : ((N₁ : ℝ) - 1) / (N₁ : ℝ) = 1 - 1 / (N₁ : ℝ) := by
        field_simp [ne_of_gt hNR₁_pos]
      linarith
    have hstep3 : 2 / (N₁ : ℝ) + x * (((N₁ : ℝ) - 1) / (N₁ : ℝ)) =
        (2 + Real.log ((N₁ : ℝ) / (N₂ : ℝ))) / (N₁ : ℝ) := by
      dsimp only [x]
      rw [hsub]
      have hne1 : (N₁ : ℝ) - 1 ≠ 0 := by linarith
      have hne2 : (N₁ : ℝ) ≠ 0 := ne_of_gt hNR₁_pos
      field_simp [hne1, hne2]
    change (1 - Real.exp (-x)) + Real.exp (-x) * α < _
    linarith [hstep1, hstep2, hstep3, hα_lt]

/-- Strict improvement over `calibratedDensity N N = 2 / (N + 1)` whenever
`N₁ > N ≥ 1`, proved via first-order Bernoulli inequality. -/
lemma calibratedDensity_lt_diag_of_gt {N₁ N : ℕ} (hN : 1 ≤ N) (hgt : N < N₁) :
    calibratedDensity N₁ N < 2 / ((N : ℝ) + 1) := by
  have hN₁_ge2 : 2 ≤ N₁ := by omega
  rcases eq_or_lt_of_le hN with rfl | hN_gt1
  · rw [Nat.cast_one]
    norm_num
    rw [calibratedDensity_one_right hN₁_ge2]
    have h1 : (0 : ℝ) < ((N₁ - 1 : ℕ) : ℝ) / (N₁ : ℝ) := by
      apply div_pos
      · exact_mod_cast (by omega : 0 < N₁ - 1)
      · exact_mod_cast (by omega : 0 < N₁)
    have h2 : (0 : ℝ) < ((1 : ℝ) / (N₁ : ℝ)) ^ ((1 : ℝ) / ((N₁ - 1 : ℕ) : ℝ)) :=
      Real.rpow_pos_of_pos (div_pos zero_lt_one (by exact_mod_cast (by omega : 0 < N₁))) _
    nlinarith [mul_pos h1 h2]
  · have hN_ge2 : 2 ≤ N := by omega
    unfold calibratedDensity
    have hcond : ¬ (N₁ ≤ 1 ∨ N = 0 ∨ N₁ < N) := by omega
    simp only [hcond, ↓reduceIte]
    let a : ℝ := ((N - 2 : ℕ) : ℝ)
    let b : ℝ := ((N₁ - N - 1 : ℕ) : ℝ)
    have ha_nn : 0 ≤ a := by positivity
    have hb_nn : 0 ≤ b := by positivity
    have hNR_eq : (N : ℝ) = 2 + a := by
      dsimp only [a]; rw [Nat.cast_sub hN_ge2]; push_cast; ring
    have hN₁R_eq : (N₁ : ℝ) = 3 + a + b := by
      dsimp only [a, b]
      rw [Nat.sub_sub, Nat.cast_sub hN_ge2, Nat.cast_sub (by omega : N + 1 ≤ N₁),
        Nat.cast_add, Nat.cast_one]
      push_cast; ring
    let α : ℝ := (2 * (N₁ : ℝ) * (N : ℝ) - (N₁ : ℝ) - (N : ℝ)) /
      ((N₁ : ℝ) * ((N₁ : ℝ) * (N : ℝ) - 1))
    let t₀ : ℝ := ((N : ℝ) / (N₁ : ℝ)) ^ ((1 : ℝ) / ((N₁ - 1 : ℕ) : ℝ))
    have hNR_pos : (0 : ℝ) < (N : ℝ) := by linarith
    have hN₁R_pos : (0 : ℝ) < (N₁ : ℝ) := by linarith
    have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
    have hden_pos : 0 < (N₁ : ℝ) * ((N₁ : ℝ) * (N : ℝ) - 1) := by
      have h2N : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge2
      have h2N₁ : (2 : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast hN₁_ge2
      exact mul_pos hN₁R_pos (by nlinarith)
    have h1_sub_α_pos : 0 < 1 - α := by
      dsimp only [α]
      rw [sub_pos, div_lt_one hden_pos]
      nlinarith
    -- Goal is 1 - t₀ * (1 - α) < 2 / (N + 1), i.e., (N - 1) / ((N + 1) * (1 - α)) < t₀
    suffices hlt_t₀ : ((N : ℝ) - 1) / (((N : ℝ) + 1) * (1 - α)) < t₀ by
      have hmul := mul_lt_mul_of_pos_right hlt_t₀ h1_sub_α_pos
      have hsimp : (((N : ℝ) - 1) / (((N : ℝ) + 1) * (1 - α))) * (1 - α) =
          1 - 2 / ((N : ℝ) + 1) := by
        field_simp [ne_of_gt h1_sub_α_pos, (by linarith : (N : ℝ) + 1 ≠ 0)]
        ring
      rw [hsimp] at hmul
      change (1 - t₀) + t₀ * α < 2 / ((N : ℝ) + 1)
      linarith
    -- Equivalently, by raising to positive integer power m = N₁ - 1 ≥ 2:
    -- (N₁ / N) < (((N + 1) * (1 - α)) / (N - 1)) ^ (N₁ - 1)
    let m : ℕ := N₁ - 1
    have hm_pos : 0 < m := by omega
    have hmR_eq : (m : ℝ) = (N₁ : ℝ) - 1 := (by rw [Nat.cast_sub (by omega : 1 ≤ N₁), Nat.cast_one] : ((N₁ - 1 : ℕ) : ℝ) = (N₁ : ℝ) - 1)
    let B : ℝ := (((N : ℝ) + 1) * (1 - α)) / ((N : ℝ) - 1)
    have hB_pos : 0 < B := by positivity
    have hδ_pos : 0 < B - 1 := by
      dsimp only [B, α]
      rw [sub_pos, one_lt_div hNm1_pos]
      have h1sub : 1 - (2 * (N₁ : ℝ) * (N : ℝ) - (N₁ : ℝ) - (N : ℝ)) /
          ((N₁ : ℝ) * ((N₁ : ℝ) * (N : ℝ) - 1)) =
          ((N : ℝ) * ((N₁ : ℝ) - 1) ^ 2) / ((N₁ : ℝ) * ((N₁ : ℝ) * (N : ℝ) - 1)) := by
        rw [one_sub_div (ne_of_gt hden_pos)]
        congr 1
        ring
      rw [h1sub, mul_div_assoc', lt_div_iff₀ hden_pos]
      rw [hNR_eq, hN₁R_eq]
      have hexp_pos :
          0 < 2 * a ^ 2 * b + 2 * a ^ 2 + 2 * a * b ^ 2 + 11 * a * b + 9 * a + 4 * b ^ 2 + 13 * b + 9 := by
        positivity
      linarith [ (by ring :
        (2 + a + 1) * ((2 + a) * (3 + a + b - 1) ^ 2) -
          (2 + a - 1) * ((3 + a + b) * ((3 + a + b) * (2 + a) - 1)) =
        2 * a ^ 2 * b + 2 * a ^ 2 + 2 * a * b ^ 2 + 11 * a * b + 9 * a + 4 * b ^ 2 + 13 * b + 9) ]
    have hbern : 1 + (m : ℝ) * (B - 1) ≤ B ^ m := by
      have hδ_nn : 0 ≤ B - 1 := le_of_lt hδ_pos
      clear * - hδ_nn
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Nat.cast_add, Nat.cast_one, pow_succ]
        have hsq : 0 ≤ (k : ℝ) * (B - 1) ^ 2 := by positivity
        nlinarith
    have hlin_gt : (N₁ : ℝ) / (N : ℝ) < 1 + (m : ℝ) * (B - 1) := by
      dsimp only [B, α]
      rw [hmR_eq]
      have h1sub : 1 - (2 * (N₁ : ℝ) * (N : ℝ) - (N₁ : ℝ) - (N : ℝ)) /
          ((N₁ : ℝ) * ((N₁ : ℝ) * (N : ℝ) - 1)) =
          ((N : ℝ) * ((N₁ : ℝ) - 1) ^ 2) / ((N₁ : ℝ) * ((N₁ : ℝ) * (N : ℝ) - 1)) := by
        rw [one_sub_div (ne_of_gt hden_pos)]
        congr 1
        ring
      rw [h1sub]
      have htot_den_pos :
          0 < (N : ℝ) * ((N : ℝ) - 1) * ((N₁ : ℝ) * ((N₁ : ℝ) * (N : ℝ) - 1)) := by
        positivity
      rw [← sub_pos]
      have hrat_eq :
          (1 + ((N₁ : ℝ) - 1) * ((((N : ℝ) + 1) *
            (((N : ℝ) * ((N₁ : ℝ) - 1) ^ 2) / ((N₁ : ℝ) * ((N₁ : ℝ) * (N : ℝ) - 1)))) /
            ((N : ℝ) - 1) - 1)) - (N₁ : ℝ) / (N : ℝ) =
          (a ^ 4 * b + a ^ 4 + 2 * a ^ 3 * b ^ 2 + 10 * a ^ 3 * b + 8 * a ^ 3 +
            a ^ 2 * b ^ 3 + 14 * a ^ 2 * b ^ 2 + 38 * a ^ 2 * b + 25 * a ^ 2 +
            5 * a * b ^ 3 + 35 * a * b ^ 2 + 67 * a * b + 37 * a +
            6 * b ^ 3 + 29 * b ^ 2 + 44 * b + 21) /
          (((N : ℝ) - 1) * (N : ℝ) * (N₁ : ℝ) * ((N₁ : ℝ) * (N : ℝ) - 1)) := by
        have hne1 : (N : ℝ) ≠ 0 := ne_of_gt hNR_pos
        have hne2 : (N : ℝ) - 1 ≠ 0 := ne_of_gt hNm1_pos
        have hne3 : (N₁ : ℝ) ≠ 0 := ne_of_gt hN₁R_pos
        have hne4 : (N₁ : ℝ) * (N : ℝ) - 1 ≠ 0 := by nlinarith
        field_simp [hne1, hne2, hne3, hne4]
        rw [hNR_eq, hN₁R_eq]
        ring
      rw [hrat_eq]
      apply div_pos
      · positivity
      · nlinarith [htot_den_pos]
    have hpow_gt : (N₁ : ℝ) / (N : ℝ) < B ^ m := lt_of_lt_of_le hlin_gt hbern
    have hinv_lt : (B⁻¹) ^ m < (N : ℝ) / (N₁ : ℝ) := by
      rw [inv_pow]
      have h1 : 1 / (B ^ m) < 1 / ((N₁ : ℝ) / (N : ℝ)) :=
        one_div_lt_one_div_of_lt (by positivity) hpow_gt
      have h2 : 1 / ((N₁ : ℝ) / (N : ℝ)) = (N : ℝ) / (N₁ : ℝ) := one_div_div _ _
      simpa [one_div, h2] using h1
    have hrpow_lt := Real.rpow_lt_rpow (by positivity) hinv_lt
      (by positivity : (0 : ℝ) < 1 / (m : ℝ))
    have hBinv_simp : ((B⁻¹) ^ m) ^ ((1 : ℝ) / (m : ℝ)) =
        ((N : ℝ) - 1) / (((N : ℝ) + 1) * (1 - α)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        mul_one_div_cancel (by exact_mod_cast (by omega : m ≠ 0)), Real.rpow_one]
      dsimp only [B]
      rw [inv_div]
    rwa [hBinv_simp] at hrpow_lt

/-- Odd-total-order refinement of the symmetric two-block bound
`2 / (1 + C(⌊(r + ρ) / 2⌋, ρ))` of Gao–Kuang–Pikhurko–Wang (`arXiv:2608.23967v1`,
Theorem 1.1 & Proposition 5.1) for every odd `r + ρ` (`n ≥ r + ρ`, `r ≥ ρ + 1`,
`ρ ≥ 1`) via asymmetric split `(k₁, k₂) = (k + 1, k)` (giving a lower-order
`O(1 / r^2)` refinement of `4 / (r + 2)` at `ρ = 1`). -/
theorem turanRatio_lt_gkpw_of_odd {n r ρ : ℕ}
    (hn : r + ρ ≤ n) (hρ : 1 ≤ ρ) (hr : ρ + 1 ≤ r) (hodd : (r + ρ) % 2 = 1) :
    turanRatio n (r + ρ) r < 2 / (1 + (((r + ρ) / 2).choose ρ : ℝ)) := by
  let k := (r + ρ) / 2
  have h2k : r + ρ = 2 * k + 1 := by omega
  have hk_ge_ρ : ρ ≤ k := by omega
  have hk1_le_r : k + 1 ≤ r := by omega
  have hle := turanRatio_le_calibratedDensity (n := n) (r := r) (k₁ := k + 1) (k₂ := k) (ρ := ρ)
    hn hk_ge_ρ (Nat.le_succ k) hk1_le_r (by omega)
  have hchoose_lt : k.choose ρ < (k + 1).choose ρ := by
    have hρ_eq : ρ = (ρ - 1) + 1 := by omega
    rw [hρ_eq, Nat.choose_succ_succ]
    simp only [Nat.succ_eq_add_one]
    have hpos : 0 < k.choose (ρ - 1) := Nat.choose_pos (by omega)
    omega
  have h1_le : 1 ≤ k.choose ρ := Nat.choose_pos hk_ge_ρ
  have hstrict := calibratedDensity_lt_diag_of_gt h1_le hchoose_lt
  rw [add_comm (1 : ℝ)]
  exact lt_of_le_of_lt hle hstrict

/-- Odd-total-order refinement of the symmetric two-block bound
`2 / (1 + C(⌊(r + ρ) / 2⌋, ρ))` of Gao–Kuang–Pikhurko–Wang (`arXiv:2608.23967v1`)
for the asymptotic Turán density `t(r + ρ, r)` whenever `r + ρ` is odd
(`r ≥ ρ + 1`, `ρ ≥ 1`; a lower-order `O(1 / r^2)` gain at `ρ = 1`). -/
theorem turanDensity_lt_gkpw_of_odd {r ρ : ℕ}
    (hρ : 1 ≤ ρ) (hr : ρ + 1 ≤ r) (hodd : (r + ρ) % 2 = 1) :
    turanDensity (r + ρ) r < 2 / (1 + (((r + ρ) / 2).choose ρ : ℝ)) := by
  let k := (r + ρ) / 2
  have hk_ge_ρ : ρ ≤ k := by omega
  have hk1_le_r : k + 1 ≤ r := by omega
  have hle := turanDensity_le_calibratedDensity (r := r) (k₁ := k + 1) (k₂ := k) (ρ := ρ)
    hk_ge_ρ (Nat.le_succ k) hk1_le_r (by omega)
  have hchoose_lt : k.choose ρ < (k + 1).choose ρ := by
    have hρ_eq : ρ = (ρ - 1) + 1 := by omega
    rw [hρ_eq, Nat.choose_succ_succ]
    simp only [Nat.succ_eq_add_one]
    have hpos : 0 < k.choose (ρ - 1) := Nat.choose_pos (by omega)
    omega
  have h1_le : 1 ≤ k.choose ρ := Nat.choose_pos hk_ge_ρ
  have hstrict := calibratedDensity_lt_diag_of_gt h1_le hchoose_lt
  rw [add_comm (1 : ℝ)]
  exact lt_of_le_of_lt hle hstrict

end TruthMines.Results.CalibratedTuranSystems
